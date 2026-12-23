module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Tally

/-! A finite source has single legs in one window, double legs in a second one and negative legs in a third. Following a prescribed leg closes it once on every opposite leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {k : Kernel I}

section
variable {a ψ : I → ℝ≥0∞} {F : (I → ℕ) → Reading I} {α m : ℕ}

theorem measurable_lab (hF : ∀ p, Measurable (F p)) (α : ℕ) :
    Measurable fun r => lab a α (fun p => F p r) := by
  induction α generalizing F with
  | zero => exact hF 0
  | succ α ih => exact Finset.measurable_sum _ fun i _ => (ih fun p => hF _).const_mul _

theorem measurable_dbl (hF : ∀ p, Measurable (F p)) (m : ℕ) :
    Measurable fun r => dbl ψ m (fun p => F p r) := by
  induction m generalizing F with
  | zero => exact hF 0
  | succ m ih => exact Finset.measurable_sum _ fun i _ => (ih fun p => hF _).const_mul _

theorem measurable_tally (hF : ∀ p, Measurable (F p)) (α m : ℕ) :
    Measurable fun r => tally a ψ α m (fun p => F p r) :=
  measurable_lab (fun u => measurable_dbl (fun v => hF (u+v)) m) α

theorem act_lab (k : Kernel I) (hF : ∀ p, Measurable (F p)) (α : ℕ) (q : I → ℝ) :
    act k (fun r => lab a α (fun p => F p r)) q = lab a α (fun p => act k (F p) q) := by
  induction α generalizing F with
  | zero => rfl
  | succ α ih =>
    have hm (i : I) : Measurable fun r => lab a α (fun p => F (p + Pi.single i 1) r) :=
      measurable_lab (fun p => hF _) α
    simp only [lab]
    rw [Marks.act_sum k Finset.univ
      (f := fun i r => a i * lab a α (fun p => F (p + Pi.single i 1) r))
      fun i _ => (hm i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [act_scale _ (hm i),ih fun p => hF _]

theorem act_dbl (k : Kernel I) (hF : ∀ p, Measurable (F p)) (m : ℕ) (q : I → ℝ) :
    act k (fun r => dbl ψ m (fun p => F p r)) q = dbl ψ m (fun p => act k (F p) q) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    have hm (i : I) : Measurable fun r => dbl ψ m (fun p => F (p + Occupation.double i) r) :=
      measurable_dbl (fun p => hF _) m
    simp only [dbl]
    rw [Marks.act_sum k Finset.univ
      (f := fun i r => ψ i * dbl ψ m (fun p => F (p + Occupation.double i) r))
      fun i _ => (hm i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [act_scale _ (hm i),ih fun p => hF _]

theorem act_tally (k : Kernel I) (hF : ∀ p, Measurable (F p)) (α m : ℕ) (q : I → ℝ) :
    act k (fun r => tally a ψ α m (fun p => F p r)) q =
      tally a ψ α m (fun p => act k (F p) q) := by
  unfold tally
  rw [act_lab k (F := fun u r => dbl ψ m (fun v => F (u+v) r))
    (fun u => measurable_dbl (fun v => hF (u+v)) m) α q]
  exact congrArg (lab a α) (funext fun u => act_dbl k (fun v => hF (u+v)) m q)

theorem lab_sum {K : Type*} (S : Finset K) (f : K → (I → ℕ) → ℝ≥0∞) :
    lab a α (fun p => ∑ c ∈ S, f c p) = ∑ c ∈ S, lab a α (f c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lab_mul (a := a) (α := α) 0 fun _ => 0
  | insert c S hc ih => simp only [Finset.sum_insert hc,lab_add,ih]

theorem dbl_sum {K : Type*} (S : Finset K) (f : K → (I → ℕ) → ℝ≥0∞) :
    dbl ψ m (fun p => ∑ c ∈ S, f c p) = ∑ c ∈ S, dbl ψ m (f c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using dbl_mul (ψ := ψ) (m := m) 0 fun _ => 0
  | insert c S hc ih => simp only [Finset.sum_insert hc,dbl_add,ih]

theorem tally_sum {K : Type*} (S : Finset K) (f : K → (I → ℕ) → ℝ≥0∞) :
    tally a ψ α m (fun p => ∑ c ∈ S, f c p) = ∑ c ∈ S, tally a ψ α m (f c) := by
  simp only [tally,dbl_sum,lab_sum]
end

/-- The reading of α legs in a, m double legs in ψ, β negative legs in b, and of the
prescribed legs p and n. -/
def word (a ψ b : I → ℝ) (α β m : ℕ) (p n : I → ℕ) : Reading I := fun r =>
  tally (fun i => ENNReal.ofReal (a i)) (fun i => ENNReal.ofReal (ψ i)) α m fun u =>
    lab (fun i => ENNReal.ofReal (b i)) β fun v => seen g (u+p) (v+n) r

variable (a ψ b : I → ℝ) (α β m : ℕ) (p n : I → ℕ)

theorem measurable_word : Measurable (word g a ψ b α β m p n) :=
  measurable_tally (fun _ => measurable_lab (fun _ => measurable_seen ..) _) _ _

/-- A negative leg at x closes on a single leg, or on one half of a double leg. -/
theorem open_negative (hq : 0 ≤ q) (x : I) :
    word g a ψ b α β m 0 (n + Pi.single x 1) q =
      α * act (mix g (spot x) a) (word g a ψ b (α-1) β m 0 n) q +
      2 * m * ∑ c, ENNReal.ofReal (ψ c) *
        act (bare g x c) (word g a ψ b α β (m-1) (Pi.single c 1) n) q := by
  let B := fun i => ENNReal.ofReal (b i)
  let G (c : I) (u : I → ℕ) : ℝ≥0∞ :=
    act (bare g x c) (fun r => lab B β fun v => seen g u (v+n) r) q
  have hG (c : I) (u : I → ℕ) : lab B β (fun v => act (bare g x c) (seen g u (v+n)) q) = G c u :=
    (act_lab _ (fun v => measurable_seen ..) β q).symm
  have hs (u : I → ℕ) : lab B β (fun v => seen g (u+0) (v+(n+Pi.single x 1)) q) =
      ∑ c, (u c : ℝ≥0∞) * G c (u - Pi.single c 1) := by
    simp only [add_zero,← add_assoc,follow_negative g hq x u (_ + n)]
    rw [lab_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [lab_mul,hG]
  have ht (c : I) (s : I → ℕ) (α m : ℕ) : tally (fun i => ENNReal.ofReal (a i))
      (fun i => ENNReal.ofReal (ψ i)) α m (fun u => G c (u+s)) =
        act (bare g x c) (word g a ψ b α β m s n) q :=
    (act_tally _ (F := fun u r => lab B β fun v => seen g (u+s) (v+n) r)
      (fun u => measurable_lab (fun v => measurable_seen ..) β) α m q).symm
  have ht' (c : I) (α m : ℕ) := ht c 0 α m
  simp only [add_zero] at ht'
  change tally _ _ α m (fun u => lab B β fun v => seen g (u+0) (v+(n+Pi.single x 1)) q) = _
  simp only [hs]
  rw [tally_sum]
  simp only [tally_choose,ht,ht']
  rw [Finset.sum_add_distrib,act_spot,Finset.mul_sum,Finset.mul_sum]

/-- A positive leg at c closes on a negative window leg or on a prescribed negative leg. -/
theorem open_positive (hq : 0 ≤ q) (c : I) :
    word g a ψ b α β m (Pi.single c 1) n q =
      β * act (mix g (spot c) b) (word g a ψ b α (β-1) m 0 n) q +
      ∑ e, (n e : ℝ≥0∞) *
        act (bare g c e) (word g a ψ b α β m 0 (n - Pi.single e 1)) q := by
  let B := fun i => ENNReal.ofReal (b i)
  let A := fun i => ENNReal.ofReal (a i)
  let D := fun i => ENNReal.ofReal (ψ i)
  let G (e : I) (β : ℕ) (n u : I → ℕ) : ℝ≥0∞ :=
    act (bare g c e) (fun r => lab B β fun v => seen g u (v+n) r) q
  have hG (e : I) (β : ℕ) (n u : I → ℕ) :
      lab B β (fun v => act (bare g c e) (seen g u (v+n)) q) = G e β n u :=
    (act_lab _ (fun v => measurable_seen ..) β q).symm
  have hs (u : I → ℕ) : lab B β (fun v => seen g (u+Pi.single c 1) (v+n) q) =
      (∑ e, β * (B e * G e (β-1) n u)) + ∑ e, (n e : ℝ≥0∞) * G e β (n - Pi.single e 1) u := by
    have hh (v : I → ℕ) : seen g (u+Pi.single c 1) (v+n) q =
        ∑ e, ((v e : ℝ≥0∞) * act (bare g c e) (seen g u (v - Pi.single e 1 + n)) q +
          (n e : ℝ≥0∞) * act (bare g c e) (seen g u (v + (n - Pi.single e 1))) q) := by
      rw [follow g hq]
      exact Finset.sum_congr rfl fun e _ =>
        split_leg v n (fun s => act (bare g c e) (seen g u s) q) e
    simp only [hh]
    rw [lab_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [lab_add,lab_mul,hG,lab_choose e fun v => act (bare g c e) (seen g u (v+n)) q,hG]
  have ht (e : I) (β : ℕ) (n : I → ℕ) : tally A D α m (fun u => G e β n u) =
      act (bare g c e) (word g a ψ b α β m 0 n) q := by
    have := act_tally (a := A) (ψ := D) (bare g c e)
      (F := fun u r => lab B β fun v => seen g (u+0) (v+n) r)
      (fun u => measurable_lab (fun v => measurable_seen ..) β) α m q
    simp only [add_zero] at this
    rw [← this]
    exact congrArg (fun H => act (bare g c e) H q) (funext fun r => by simp only [word,add_zero]; rfl)
  change tally A D α m (fun u => lab B β fun v => seen g (u+Pi.single c 1) (v+n) q) = _
  simp only [hs]
  rw [show tally A D α m (fun u => (∑ e, β * (B e * G e (β-1) n u)) +
      ∑ e, (n e : ℝ≥0∞) * G e β (n - Pi.single e 1) u) =
      tally A D α m (fun u => ∑ e, β * (B e * G e (β-1) n u)) +
      tally A D α m (fun u => ∑ e, (n e : ℝ≥0∞) * G e β (n - Pi.single e 1) u) by
    simp only [tally,dbl_add,lab_add],tally_sum,tally_sum]
  simp only [tally_mul,ht]
  rw [act_spot,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
