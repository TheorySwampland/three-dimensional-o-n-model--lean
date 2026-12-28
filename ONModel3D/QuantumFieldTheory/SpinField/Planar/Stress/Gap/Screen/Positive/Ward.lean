module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Bound

/-! A single lattice current controls the two end fields across a nonnegative middle profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open XY.Current (internalBonds)

variable {R : ℕ} {t : ℝ} {w : Site → ℝ}

private theorem vanished (φ : Site → ℝ) (hi : ∀ x ∈ Pressure.inner R, φ x = 0) (x : Site) :
    φ x * u R t x = 0 := by
  by_cases hx : x ∈ Pressure.inner R
  · exact mul_eq_zero_of_left (hi x hx) _
  simp [u, hx]

private theorem dominated (hw : 0 ≤ w) (φ : Site → ℝ) (hp : 0 ≤ φ)
    (hs : ∀ x ∈ Pressure.seam R, φ x = 1) (x : Site) :
    v R t x ≤ φ x * (v R t + w) x := by
  rw [Pi.add_apply, mul_add]
  have h : φ x * v R t x = v R t x := by
    by_cases hx : x ∈ Pressure.seam R
    · rw [hs x hx, one_mul]
    simp [v, hx]
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (hp x) (hw x))

theorem ward (o : ↥(Pressure.volume R)) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (φ : Site → ℝ) (hp : 0 ≤ φ)
    (hi : ∀ x ∈ Pressure.inner R, φ x = 0) (hs : ∀ x ∈ Pressure.seam R, φ x = 1) :
    cross (W o) (u R t + v R t + w) (v R t) (u R t) ≤
      -Twist.average (tilt (W o) (v R t + w) (u R t))
        (sample (Pressure.volume R) (fun σ => ∑ e ∈ internalBonds (Pressure.left R),
          (φ (target e) - φ e.1) * Current.bond betaChi e.2 e.1 σ)) := by

  let Ω := Pressure.volume R
  let J := XY.freeCoupling betaChi (Pressure.left R) Ω
  let a := values Ω (v R t + w)
  let b := values Ω (u R t)
  let f := values Ω φ
  have hf (i : ↥Ω) : f i * b i = 0 := vanished φ hi i.val
  have he := Plane.local_ward (first o) (last o) J a b f
  simp only [hf, zero_mul, Finset.sum_const_zero, add_zero] at he
  have hc : (fun σ : Pattern 2 Ω =>
      sample Ω (gradient (Pressure.left R) φ) (XY.points _ σ)) =
      Capacity.current (first o) (last o) J 0 1 f :=
    funext (current_eq o (Pressure.left_subset R) φ)
  have hh : u R t + v R t + w = v R t + w + u R t := by abel
  change _ ≤ -Twist.average (tilt (Twist.graphWeight (first o) (last o) J) (v R t + w)
    (u R t)) (sample Ω (gradient (Pressure.left R) φ))
  rw [average_tilt, hc, ← he, hh]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha : 0 ≤ a := values_nonneg (add_nonneg (v_nonneg R ht) hw)
  have hb : 0 ≤ b := values_nonneg (u_nonneg R ht)
  have hk := U_nonneg o (v R t + w + u R t) ht i
  refine mul_le_mul (dominated hw φ hp hs i.val) ?_ hk (mul_nonneg (hp i.val) (ha i))
  have hu := Plane.arrival_lower (first o) (last o) (W_nonneg R) ha hb i
  simp only [U, W, induced, Dose.K_eq]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
