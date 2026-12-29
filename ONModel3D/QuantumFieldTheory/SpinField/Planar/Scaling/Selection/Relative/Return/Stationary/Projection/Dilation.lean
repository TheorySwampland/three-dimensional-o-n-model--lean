module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Velocity

/-! Dilation of one formal variable commutes with the finite
Boltzmann recursion and therefore with every actual posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Restart.Layer (potential potentialMap)
open Module Center Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E]

def seriesDilation (j : ι) (t : ℝ) (w : Series ι E) : Series ι E :=
  ofFn fun d => t^(d j) • term d w

omit [DecidableEq ι] [Fintype ι] in
theorem dilated_radial (j : ι) (w : Series ι E) (d : ι →₀ ℕ) :
    Radial d.degree (fun t => term d (seriesDilation j t w)) :=
  Radial.power (Finsupp.le_degree j d) _

omit [DecidableEq ι] [Fintype ι] in
theorem dilation_velocity (j : ι) (d : ι →₀ ℕ) (v : E) :
    velocity (fun t : ℝ => t^(d j) • v) 1 = (d j : ℝ) • v := by
  apply HasVelocity.eq
  intro L
  simpa only [map_smul,smul_eq_mul,one_pow,mul_one] using
    (hasDerivAt_pow (d j) (1:ℝ)).mul_const (L v)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) A}
    {hk : K.push q = q} {e : Estimates hk}

private theorem times_scaled (r s : ℝ) (x y : regular hk) :
    times (r • x) (s • y) = (r*s) • times x y := by
  calc
    _ = r • times (s • y) x := (times_comm _ _).trans (map_smul (multiply (s • y)) r x)
    _ = r • times x (s • y) := congrArg (r • ·) (times_comm _ _)
    _ = _ := by
      change r • multiply x (s • y) = (r*s) • multiply x y
      rw [map_smul,smul_smul]

omit [Fintype ι] in
private theorem weight_product (j : ι) (t : ℝ) {d : ι →₀ ℕ}
    {a : (ι →₀ ℕ) × (ι →₀ ℕ)} (ha : a ∈ antidiagonal d) :
    t^(a.1 j)*t^(a.2 j) = t^(d j) := by
  rw [← pow_add,← Finsupp.add_apply,mem_antidiagonal.mp ha]

theorem entry_dilation (j : ι) (t : ℝ) {h : Row ι hk} (h₀ : h 0 = 0)
    (d : ι →₀ ℕ) :
    (boltzmann e (fun a => t^(a j) • h a) (by simp [h₀])).entry d =
      t^(d j) • (boltzmann e h h₀).entry d := by
  let u : Row ι hk := fun a => t^(a j) • h a
  have hu : u 0 = 0 := by simp [u,h₀]
  have hp (n : ℕ) (a : ι →₀ ℕ) :
      term a (repeatedPower e (fun _ => u) n 0) =
        t^(a j) • term a (repeatedPower e (fun _ => h) n 0) := by
    induction n generalizing a with
    | zero =>
      simp only [repeated_zero,term_embed]
      split
      · subst a
        simp
      simp
    | succ n ih =>
      rw [repeated_next,repeated_next,smul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [ih,show u b.1 = t^(b.1 j) • h b.1 from rfl,times_scaled,weight_product j t hb]
  change (boltzmann e u hu).entry d = _
  rw [entry_rows e (fun _ => u) (fun _ => hu) d d.degree le_rfl 0,
    entry_rows e (fun _ => h) (fun _ => h₀) d d.degree le_rfl 0,smul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [hp,smul_comm ((n.factorial:ℝ)⁻¹) (t^(d j))]

private theorem read_dilation (j : ι) (t : ℝ) {w z : Density ι e}
    (he : ∀ d, z.entry d = t^(d j) • w.entry d)
    (S : Finset Site) (f : regular hk) (d : ι →₀ ℕ) :
    Insertion.read z S f d = t^(d j) • Insertion.read w S f d := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    rw [recursion z,recursion w,he,smul_sub,smul_sum]
    have hh : times (t^(d j) • w.entry d) f = t^(d j) • times (w.entry d) f := by
      rw [times_comm]
      exact (map_smul (multiply f) _ _).trans (congrArg (_ • ·) (times_comm _ _))
    rw [hh,map_smul]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [he,map_smul,ih a.2 (earlier_mem ha).2,times_scaled,
      weight_product j t (mem_of_mem_erase ha)]

theorem predicts_dilation (j : ι) (t : ℝ) {h : Series ι (regular hk)} (h₀ : term 0 h = 0)
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {S : ℕ → Finset Site}
    (hT : Predicts (weight_box e h h₀) S T) :
    Predicts (weight_box e (seriesDilation j t h) (by simp [seriesDilation,h₀]))
      S (fun d => t^(d j) • T d) := by
  intro d f
  change Strong hk (fun n =>
    Insertion.read (weight_box e (seriesDilation j t h) (by simp [seriesDilation,h₀]) n) (S n) f d)
    (t^(d j) • T d f)
  have he (n : ℕ) (a : ι →₀ ℕ) :
      (weight_box e (seriesDilation j t h) (by simp [seriesDilation,h₀]) n).entry a =
        t^(a j) • (weight_box e h h₀ n).entry a := by
    have hentry : (fun a => potential hk n (term a (seriesDilation j t h))) =
        fun a => t^(a j) • potential hk n (term a h) := by
      funext k
      change potential hk n (t^(k j) • term k h) = _
      exact map_smul (potentialMap hk n) _ _
    have hh : potential hk n (term 0 h) = 0 := by rw [h₀,Meet.Restart.Layer.potential_zero]
    have he' := entry_dilation (e := e) j t (h := fun a => potential hk n (term a h)) hh a
    unfold weight_box
    rw [boltzmann_eq e hentry]
    exact he'
  simp_rw [read_dilation j t (he _)]
  change Strong hk (t^(d j) • fun n => Insertion.read (weight_box e h h₀ n) (S n) f d) _
  exact (hT d f).scaled (t^(d j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
