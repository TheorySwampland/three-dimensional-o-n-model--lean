module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Translate

/-! The cell channel, including a translation of its lattice root,
is exactly a linear measurement of the scaled field. Its moving
test tends uniformly to the corresponding continuum channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open Response.Cell (average_zero)

variable (W : Grid.Window) (k : ℝ) (hk : 1 ≤ k) (g : SpinGroup 3) (u : ℝ)
    (b : Option Axis) (a : Spacing)

def shape : RealTest := Sensor.sample W k hk g u b 3 a 0

theorem shape_compact : HasCompactSupport ⇑(shape W k hk g u b a) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (Sensor.sample_support W k hk g u b 3 a 0)

theorem shape_apply (y : Point 2) :
    shape W k hk g u b a y = Real.sqrt u * Real.sqrt (k^3) *
      W.profile k b g (k • (a.val⁻¹ • y)) := by
  rw [shape,Sensor.sample_apply,sub_self,Real.rpow_zero,one_mul,sub_zero]
  rfl

theorem profile (c : ℝ) (y : Point 2) :
    (window W c).profile k b g y = c * W.profile k b g y := by
  cases b with
  | none => rfl
  | some i =>
    simp only [Grid.Window.profile,window]
    rw [fderiv_const_mul (W.smooth.differentiable (by simp) _) c]
    rfl

theorem shape_scaled (Δ c : ℝ) (x : Point 2) :
    averageTest (shape W k hk g u b a) (shape_compact W k hk g u b a)
      (c * a.val ^ (Δ-3)) 0 x = Sensor.sample (window W c) k hk g u b Δ a x := by
  ext y
  rw [averageTest_apply,average_zero,shape_apply,Sensor.sample_apply,Sensor.raw,profile]
  ring

def sensorTest (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (d : Point 2) : RealTest :=
  averageTest (shape W k hk g u b a) (shape_compact W k hk g u b a)
    (conversion ν z a n) (spacing a n).val ((spacing a n).val • d)

theorem sensor_motion {ν : Grid.Law} {z : Spacing → Spacing}
    {c Δ : ℝ} {m : ℕ → ℕ} (h : Unit ν z Δ c m)
    {d : ℕ → Point 2} {x : Point 2}
    (hd : Tendsto (fun j => (spacing a (m j)).val • d j) atTop (𝓝 x)) :
    Motion (fun j => sensorTest W k hk g u b a ν z (m j) (d j))
      (Sensor.sample (window W c) k hk g u b Δ a x) := by
  rw [← shape_scaled]
  exact averageTest_motion (shape_compact W k hk g u b a) (h.convert a)
    ((spacing_vanishing a).comp h.indices.tendsto_atTop) hd

private theorem coordinates {n : ℕ} (hn : 0 < n) (y : Site) (d t : Point 2) :
    k • (a.val⁻¹ • (position (spacing a n) y - (spacing a n).val • d +
      (spacing a n).val • t)) = (k/n) • (Grid.embed y + t - d) := by
  change k • (a.val⁻¹ • ((spacing a n).val • Grid.embed y - _ + _)) = _
  rw [← smul_sub,← smul_add,sub_add_eq_add_sub,smul_smul,smul_smul,spacing_val a hn]
  have hp : 0 < a.val := a.property
  congr 1
  field_simp

theorem sensor_weight (ν : Grid.Law) (z : Spacing → Spacing) {n : ℕ} (hn : 0 < n)
    (d : Point 2) (y : Site) :
    (spacing a n).val^3 * (z (spacing a n)).val *
      sensorTest W k hk g u b a ν z n d (position (spacing a n) y) =
        W.weight ν k n g u d b y := by
  have h₁ : 0 < (spacing a n).val := (spacing a n).property
  have h₂ : 0 < (z (spacing a n)).val := (z (spacing a n)).property
  simp only [sensorTest,averageTest_apply,Response.Cell.average,shape_apply,coordinates k a hn,
    integral_const_mul,conversion,Grid.Window.weight]
  field_simp

theorem channel_raw {S : LatticeFamily} (hS : IsRawField S)
    (ν : Grid.Law) (z : Spacing → Spacing) {n r : ℕ} (hn : 0 < n)
    (d : Point 2) (v : Site) (i : Fin 2)
    (hs : ∀ y, W.weight ν k n g u d b y ≠ 0 → y ∈ box r) (σ : SpinConfiguration 2) :
    W.channel ν r k n g u d b i (shiftSpin v σ) =
      ((z (spacing a n)).val • S (spacing a n) σ)
        (componentTest i (sensorTest W k hk g u b a ν z n (d + Grid.embed v))) := by
  rw [W.channel_eq_tsum hs]
  have he : (∑' y : Site, W.weight ν k n g u d b y * (shiftSpin v σ y).val i) =
      ∑' y : Site, W.weight ν k n g u (d + Grid.embed v) b y * (σ y).val i := by
    rw [← (Equiv.addLeft v).tsum_eq
      (fun y => W.weight ν k n g u (d + Grid.embed v) b y * (σ y).val i)]
    refine tsum_congr fun y => ?_
    change _ = W.weight ν k n g u (d + Grid.embed v) b (v+y) * (σ (v+y)).val i
    rw [← W.weight_translate,add_sub_cancel_right]
    rfl
  rw [he]
  let e := spacing a n
  let q := sensorTest W k hk g u b a ν z n (d + Grid.embed v)
  have ht : HasSum (fun y : Site =>
      W.weight ν k n g u (d + Grid.embed v) b y * (σ y).val i)
      (((z e).val • S e σ) (componentTest i q)) := by
    apply (((lattice_scaled hS z) e).2 σ (componentTest i q)).congr_fun
    intro y
    rw [inner_componentTest (N := 2) i q (fun j => e.val * (y j : ℝ)) (σ y).val,
      ← sensor_weight W k hk g u b a ν z hn]
    change e.val^3 * (z e).val * q (position e y) * (σ y).val i =
      e.val^3 * (z e).val * (q (position e y) * (σ y).val i)
    rw [mul_assoc]
  exact ht.tsum_eq

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
