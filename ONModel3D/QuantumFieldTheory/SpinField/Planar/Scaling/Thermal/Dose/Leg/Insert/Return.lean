module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Matrix

/-! Measure the projection coefficients against the vacuum at
the same time step. The subtraction at the antipode has a
factor of four from the two half-radius buffers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral.Angular (step step_limit)

variable {E : Type} {p : ℝ}

open Neutral (MatrixElement ground derivative)
open Neutral.Angular (exponent)


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℝ}
    (J : E →ₗᵢ[ℝ] Magnetic K Δ)

theorem small :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ UnitRadius (buffer n) ∧ buffer n < 1/4 := by
  filter_upwards [eventually_ge_atTop 2,buffer_small] with n hn ht
  exact ⟨hn,⟨ht.1,ht.2.le.trans (by norm_num)⟩,ht.2⟩

theorem polarities (h : Geometry K Δ) (v w : Option E) (hw : fixed J i w) :
    ∀ᶠ n : ℕ in atTop,
      Neutral.even (matrix J d i n true) (matrix J d i n false)
        (Real.exp (n*Δ)) v w = evenForm i (front J d i) n v w ∧
      Neutral.odd (matrix J d i n true) (matrix J d i n false)
        (2*Δ * Real.exp (n*(Δ+1))) v w = 2*Δ * (4 * oddForm i (front J d i) n v w) := by
  filter_upwards [small] with n hn
  have hh := split (d := d) J h hn.1 hn.2.1 v w hw
  dsimp only at hh
  constructor
  · rw [Neutral.even,← mul_div_assoc,mul_add,hh.1,hh.2]
    ring
  · have hs : Real.exp (n*(Δ+1)) = Real.exp (n*Δ) / step n := by
      rw [mul_add,mul_one,Real.exp_add,step,Real.exp_neg,div_inv_eq_mul]
    have ht := (step_unit n).1
    rw [Neutral.odd,hs]
    rw [show 2*Δ * (Real.exp (n*Δ) / step n) *
      ((matrix J d i n true v w - matrix J d i n false v w) / 2) =
        Δ / step n * (Real.exp (n*Δ) * matrix J d i n true v w -
          Real.exp (n*Δ) * matrix J d i n false v w) by ring,hh.1,hh.2,buffer]
    field_simp
    ring

theorem extract {X Y : ℕ → ℝ} {a b c q : ℝ}
    (hx : Tendsto X atTop (𝓝 a)) (hy : Tendsto Y atTop (𝓝 b))
    (he : ∀ᶠ n : ℕ in atTop,
      X n + buffer n * Y n = Neutral.Angular.response c q (step n) ∧
      X n - buffer n * Y n = Neutral.Angular.response c q (-step n)) :
    a = c ∧ 4*b = -q*c := by
  constructor
  · refine tendsto_nhds_unique hx ((Neutral.Angular.mean c q).congr' ?_)
    filter_upwards [he] with n hn
    rw [← hn.1,← hn.2]
    ring
  refine tendsto_nhds_unique (hy.const_mul 4) ((Neutral.Angular.difference c q).congr' ?_)
  filter_upwards [he] with n hn
  have hp := (step_unit n).1
  rw [← hn.1,← hn.2,buffer]
  field_simp
  ring

theorem anchor [FiniteDimensional ℝ E] (h : Geometry K Δ) (i : Fin 3) (v : Option E)
    (ha : ∀ (b : Bool) (t : ℝ), 0 < t → t < 1/4 →
      ⟪front J d i v,normalized (magneticExtension K) Δ Δ t
        (pole K Δ (signed b (site (pair i).1)))⟫_ℝ =
      Neutral.Angular.response (ground (Neutral.Dipole.source J) v) (exponent Δ d v)
        (signed b (Buffer.shrink*t)))
    {a b : ℝ}
    (hx : Tendsto (fun n => evenForm i (front J d i) n v none) atTop (𝓝 a))
    (hy : Tendsto (fun n => oddForm i (front J d i) n v none) atTop (𝓝 b)) :
    a = ground (Neutral.Dipole.source J) v ∧
    4*b = derivative (Neutral.Dipole.source J) Δ d v := by
  have hd : derivative (Neutral.Dipole.source J) Δ d v =
      -exponent Δ d v * ground (Neutral.Dipole.source J) v := by
    cases v <;> simp only [derivative,exponent,ground] <;> ring
  rw [hd]
  refine extract hx hy ?_
  filter_upwards [small] with n hn
  have hs := split (d := d) J h hn.1 hn.2.1 v none (i := i) trivial
  dsimp only at hs
  have he : Buffer.shrink * buffer n = step n := by unfold Buffer.shrink buffer; ring
  have hp := ha true _ hn.2.1.1 hn.2.2
  have hm := ha false _ hn.2.1.1 hn.2.2
  rw [he] at hp hm
  rw [← hs.1,← hs.2,scaled J hn.1,scaled J hn.1,ite_eq_left rfl,
    ite_eq_right (by decide : false ≠ true),back,flip_site h,ite_eq_right (pair_ne i).1]
  exact ⟨hp,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
