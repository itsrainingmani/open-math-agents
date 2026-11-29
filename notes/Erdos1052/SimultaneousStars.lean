import Mathlib

/-!
# Simultaneous binary supply of pure branching trees

When p+1 is twice a product of an odd number of Mersenne primes larger than
three, p is five modulo eight. Any finite collection of prime roots in this
residue class divides a common binary source. The numerical example also
certifies simple root valuations and rules out all six leaves in the source.
It is a local configuration of two disjoint trees.
-/
namespace SimultaneousStars
private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (primes : ∀ t ∈ factors, t.Prime) (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t ts ih =>
    obtain h | h := hq.dvd_mul.mp (show q ∣ t * ts.prod from hd)
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (primes t (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun z hz => primes z (by simp [hz])) h))

/-- Lucas' criterion with an explicit factor list for checking each exponent. -/
private theorem prime_cert (n : ℕ) (g : ZMod n) (factors : List ℕ)
    (fac : n-1 = factors.prod) (prime : ∀ t ∈ factors, t.Prime)
    (one : g^(n-1) = 1) (rest : ∀ t ∈ factors, g^((n-1)/t) ≠ 1) : n.Prime := by
  apply lucas_primality n g one
  intro q hq hd
  exact rest q (prime_mem_factors hq factors prime (fac ▸ hd))

private theorem periodic_seed {m a residue roots : ℕ} (cop : Nat.Coprime 2 m)
    (modeq : Nat.ModEq m (2^a) residue) (check : Nat.gcd (residue+1) m = roots) (t : ℕ) :
    Nat.gcd (2^(a+t*Nat.totient m)+1) m = roots := by
  have cycle : Nat.ModEq m (2^(t * Nat.totient m)) 1 := by
    rw [Nat.mul_comm t, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow t
  have e : Nat.ModEq m (2^(a+t*Nat.totient m)+1) (residue+1) := by
    rw [pow_add]
    simpa only [mul_one] using (modeq.mul cycle).add_right 1
  exact e.gcd_eq.trans check

theorem mul_odd_mersennes (L : List ℕ) (odd : Odd L.length)
    (res : ∀ q∈L, q%8=7) : (2*L.prod-1)%8=5 := by
  have step (T : List ℕ) (all : ∀ q∈T,q%8=7) : T.prod%8=if Even T.length then 1 else 7 := by
    induction T with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons,Nat.mul_mod, all x (by simp), ih (fun q h=>all q (by simp [h]))]
      simp only [List.length_cons, Nat.even_add_one]
      split_ifs <;> decide
  have prod := step L res
  have ne : ¬Even L.length := by rintro ⟨i,hi⟩; obtain ⟨j,hj⟩ := odd; omega
  rw [if_neg ne] at prod
  omega

theorem shared_binary_source (P : Finset ℕ)
    (valid : ∀ p∈P,p.Prime ∧ p%8=5) :
    ∃ u : ℕ, Odd u ∧ ∀ z : ℕ, Odd z → ∀ p∈P,p∣2^(2*(u*z))+1 := by
  classical
  let u := ∏ p∈P,p/4
  have o (p : ℕ) (hp : p∈P) : Odd (p/4) := by
    have res := (valid p hp).2
    exact ⟨p/8,by omega⟩
  have prodOdd (T : Finset ℕ) (sub : T ⊆ P) : Odd (∏ p∈T,p/4) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert t T miss ih =>
      rw [Finset.prod_insert miss]
      exact (o t (sub (Finset.mem_insert_self ..))).mul (ih fun x hx => sub (Finset.mem_insert_of_mem hx))
  have ou : Odd u := prodOdd P (fun _ h=>h)
  refine ⟨u,ou,?_⟩
  intro z oz p hp
  let _ : Fact p.Prime := ⟨(valid p hp).1⟩
  have residue := (valid p hp).2
  have sym : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [residue,show p%2=1 by omega]
  have euler := legendreSym.eq_pow p 2
  rw [sym] at euler
  norm_num at euler
  have base : p∣2^(2*(p/4))+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [show 2*(p/4)=p/2 by omega]
    linear_combination -euler
  obtain ⟨w,hw⟩ := Finset.dvd_prod_of_mem (fun p : ℕ=>p/4) hp
  change u=p/4*w at hw
  have ow := (Nat.odd_mul.mp (hw ▸ ou : Odd (p/4*w))).2
  rw [hw,show 2*(p/4*w*z)=(2*(p/4))*(w*z) by ring,pow_mul]
  exact base.trans (by simpa using (ow.mul oz).nat_add_dvd_pow_add_pow (2^(2*(p/4))) 1)

private theorem prime2106857 : Nat.Prime 2106857 := by
  refine prime_cert 2106857 3 [2, 2, 2, 53, 4969] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> first | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime227540557 : Nat.Prime 227540557 := by
  refine prime_cert 227540557 5 [2, 2, 3, 3, 3, 2106857] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> first | exact prime2106857 | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime21817 : Nat.Prime 21817 := by
  refine prime_cert 21817 7 [2, 2, 2, 3, 3, 3, 101] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> first | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime73305121 : Nat.Prime 73305121 := by
  refine prime_cert 73305121 26 [2, 2, 2, 2, 2, 3, 5, 7, 21817] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> first | exact prime21817 | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime733051211 : Nat.Prime 733051211 := by
  refine prime_cert 733051211 2 [2, 5, 73305121] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> first | exact prime73305121 | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime272695050493 : Nat.Prime 272695050493 := by
  refine prime_cert 272695050493 6 [2, 2, 3, 31, 733051211] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> first | exact prime733051211 | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime524287 : Nat.Prime 524287 := by
  refine prime_cert 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> first | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime131071 : Nat.Prime 131071 := by
  refine prime_cert 131071 3 [2, 3, 5, 17, 257] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> first | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

theorem two_ternary_stars (j : ℕ) :
    let m := 227540557^2*272695050493^2*(7*31*524287*127*8191*131071)
    227540557+1=2*(7*31*524287) ∧ 272695050493+1=2*(127*8191*131071) ∧
    (∀ p∈([227540557, 272695050493, 7, 31, 524287, 127, 8191, 131071] : List ℕ),p.Prime) ∧
    (7+1=2^3 ∧ 31+1=2^5 ∧ 524287+1=2^19 ∧ 127+1=2^7 ∧ 8191+1=2^13 ∧ 131071+1=2^17) ∧
    Nat.gcd (2^(2585382641974906398+j*Nat.totient m)+1) m = 227540557*272695050493 := by
  intro m
  refine ⟨by decide,by decide,?_,by decide,?_⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime227540557 | exact prime272695050493 | exact prime524287 | exact prime131071 | norm_num1
  · have raw : Nat.ModEq m (2^2585382641974906398) 19584725068234781471336175310723232048911943567830871777090 := by
      rw [show m=59723909327902763977258997714753738967027949096954706653513 by decide]
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp only [Nat.cast_pow,Nat.cast_ofNat]
      reduce_mod_char
    exact periodic_seed (by decide) raw (by decide) j

/-- The unrestricted shift-divisor relation used in the fork-counting target. -/
abbrev Down (x y : ℕ) : Prop :=
  Relation.ReflTransGen (fun v q : ℕ => q.Prime ∧ 2 < q ∧ q ∣ v + 1) x y

def HasCollision (p : ℕ) : Prop :=
  ∃ x u v r : ℕ, Down p x ∧ u.Prime ∧ 2 < u ∧ v.Prime ∧ 2 < v ∧
    u * v ∣ x + 1 ∧ Down u r ∧ Down v r

private theorem misses_terminal {p q k : ℕ} (prime : q.Prime) (large : 2 < q)
    (shift : p + 1 = 2^k) (divides : q ∣ p + 1) : False := by
  rw [shift] at divides
  have := Nat.le_of_dvd (by decide : 0 < 2) (prime.dvd_of_dvd_pow divides)
  omega

private theorem terminal_descendant {p r k : ℕ} (shift : p + 1 = 2^k)
    (path : Down p r) : p = r := by
  rcases path.cases_head with here | ⟨q, edge, _⟩
  · exact here
  · exact (misses_terminal edge.1 edge.2.1 shift edge.2.2).elim

private theorem no_collision {p : ℕ}
    (child : ∀ q, q.Prime → 2 < q → q ∣ p + 1 →
      (∃ k : ℕ, q + 1 = 2^k) ∧ ¬q*q ∣ p + 1) : ¬HasCollision p := by
  rintro ⟨x,u,v,r,path,pu,ou,pv,ov,uv,ur,vr⟩
  have du := (dvd_mul_right u v).trans uv
  have dv := (dvd_mul_left v u).trans uv
  rcases path.cases_head with eq | ⟨q,edge,rest⟩
  · subst x
    obtain ⟨⟨_,ut⟩,sq⟩ := child u pu ou du
    obtain ⟨⟨_,vt⟩,_⟩ := child v pv ov dv
    have same := (terminal_descendant ut ur).trans (terminal_descendant vt vr).symm
    exact sq (same ▸ uv)
  · obtain ⟨⟨_,qt⟩,_⟩ := child q edge.1 edge.2.1 edge.2.2
    have eq := terminal_descendant qt rest
    exact misses_terminal pu ou (eq ▸ qt) du

/-- Neither tree in the simultaneous-source witness contains any collision. -/
theorem both_roots_collision_free : ¬HasCollision 227540557 ∧ ¬HasCollision 272695050493 := by
  constructor <;> apply no_collision <;> intro q prime large divides
  · have mem := prime_mem_factors prime [2,7,31,524287]
      (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro t (rfl|rfl|rfl|rfl) <;>
          first | exact prime524287 | norm_num1) (show q ∣ [2,7,31,524287].prod from divides)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · omega
    · exact ⟨⟨3,rfl⟩,by decide⟩
    · exact ⟨⟨5,rfl⟩,by decide⟩
    · exact ⟨⟨19,rfl⟩,by decide⟩
  · have mem := prime_mem_factors prime [2,127,8191,131071]
      (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro t (rfl|rfl|rfl|rfl) <;>
          first | exact prime131071 | norm_num1) (show q ∣ [2,127,8191,131071].prod from divides)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · omega
    · exact ⟨⟨7,rfl⟩,by decide⟩
    · exact ⟨⟨13,rfl⟩,by decide⟩
    · exact ⟨⟨17,rfl⟩,by decide⟩

/-- On this exact support all four nonmaximal children have a dyadic payout. -/
theorem four_marks_dyadic :
    let S : Finset ℕ := {227540557,272695050493,7,31,524287,127,8191,131071}
    let children (p : ℕ) := S.filter (fun q => q ∣ 1+p)
    let smaller (p : ℕ) := (children p).filter (fun q => ∃ r ∈ children p, q < r)
    227540557*272695050493*(∏ p∈S, (1+p)) = 2^66*(∏ p∈S, p) ∧
      (S.biUnion (fun p => (smaller p).image (Prod.mk p))).card = 4 := by decide

end SimultaneousStars
#print axioms SimultaneousStars.mul_odd_mersennes
#print axioms SimultaneousStars.shared_binary_source
#print axioms SimultaneousStars.two_ternary_stars
#print axioms SimultaneousStars.both_roots_collision_free
#print axioms SimultaneousStars.four_marks_dyadic
