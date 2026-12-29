module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Channel

/-! # Recording a real lattice width at fixed physical radius

The common spacing rescales cell averages, while the channel width
may take any real value compatible with the physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh

open Stress Stress.Shear.Net.Law
open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

open Limit (shape shape_compact shape_apply shape_scaled averageTest averageTest_motion
  averageTest_apply Motion)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin

variable (W : Grid.Window) (k : ℝ) (hk : 1 ≤ k) (g : SpinGroup 3) (u : ℝ)
    (b : Option Axis) (a : Spacing)

def conversion (ν : Grid.Law) (z : Spacing → Spacing) (e : Spacing) (ℓ : ℝ) :=
  Grid.normalization ν ℓ / (e.val ^ 3 * (z e).val)

def sensorTest (ν : Grid.Law) (z : Spacing → Spacing) (e : Spacing) (ℓ : ℝ) (d : Point 2) :
    RealTest :=
  averageTest (shape W k hk g u b a) (shape_compact W k hk g u b a)
    (conversion ν z e ℓ) e.val (e.val • d)

theorem sensor_motion {ν : Grid.Law} {z : Spacing → Spacing}
    {e : ℕ → Spacing} {ℓ : ℕ → ℝ} {c Δ : ℝ} (he : Vanishing e)
    (hc : Tendsto (fun j => conversion ν z (e j) (ℓ j)) atTop (𝓝 (c * a.val ^ (Δ-3))))
    {d : ℕ → Point 2} {x : Point 2}
    (hd : Tendsto (fun j => (e j).val • d j) atTop (𝓝 x)) :
    Motion (fun j => sensorTest W k hk g u b a ν z (e j) (ℓ j) (d j))
      (Sensor.sample (Limit.window W c) k hk g u b Δ a x) := by
  rw [← shape_scaled]
  exact averageTest_motion (shape_compact W k hk g u b a) hc he hd

private theorem coordinates {e : Spacing} {ℓ : ℝ} (he : e.val * ℓ = a.val)
    (y : Site) (d t : Point 2) :
    k • (a.val⁻¹ • (position e y - e.val • d + e.val • t)) =
      (k/ℓ) • (Grid.embed y + t - d) := by
  change k • (a.val⁻¹ • (e.val • Grid.embed y - _ + _)) = _
  rw [← smul_sub,← smul_add,sub_add_eq_add_sub,smul_smul,smul_smul,← he]
  have hp : 0 < e.val := e.property
  congr 1
  field_simp

theorem sensor_weight (ν : Grid.Law) (z : Spacing → Spacing) {e : Spacing} {ℓ : ℝ}
    (he : e.val * ℓ = a.val) (d : Point 2) (y : Site) :
    e.val^3 * (z e).val * sensorTest W k hk g u b a ν z e ℓ d (position e y) =
        W.weight ν k ℓ g u d b y := by
  have h₁ : 0 < e.val := e.property
  have h₂ : 0 < (z e).val := (z e).property
  simp only [sensorTest,averageTest_apply,Response.Cell.average,shape_apply,coordinates k a he,
    integral_const_mul,conversion,Grid.Window.weight]
  field_simp

theorem channel_raw {S : LatticeFamily} (hS : IsRawField S)
    (ν : Grid.Law) (z : Spacing → Spacing) {e : Spacing} {ℓ : ℝ} {r : ℕ}
    (h : e.val * ℓ = a.val)
    (d : Point 2) (v : Site) (i : Fin 2)
    (hs : ∀ y, W.weight ν k ℓ g u d b y ≠ 0 → y ∈ box r) (σ : SpinConfiguration 2) :
    W.channel ν r k ℓ g u d b i (shiftSpin v σ) =
      ((z e).val • S e σ)
        (componentTest i (sensorTest W k hk g u b a ν z e ℓ (d + Grid.embed v))) := by
  rw [W.channel_eq_tsum hs]
  have he : (∑' y : Site, W.weight ν k ℓ g u d b y * (shiftSpin v σ y).val i) =
      ∑' y : Site, W.weight ν k ℓ g u (d + Grid.embed v) b y * (σ y).val i := by
    rw [← (Equiv.addLeft v).tsum_eq
      (fun y => W.weight ν k ℓ g u (d + Grid.embed v) b y * (σ y).val i)]
    refine tsum_congr fun y => ?_
    change _ = W.weight ν k ℓ g u (d + Grid.embed v) b (v+y) * (σ (v+y)).val i
    rw [← W.weight_translate,add_sub_cancel_right]
    rfl
  rw [he]
  let q := sensorTest W k hk g u b a ν z e ℓ (d + Grid.embed v)
  have ht : HasSum (fun y : Site =>
      W.weight ν k ℓ g u (d + Grid.embed v) b y * (σ y).val i)
      (((z e).val • S e σ) (componentTest i q)) := by
    apply (((lattice_scaled hS z) e).2 σ (componentTest i q)).congr_fun
    intro y
    rw [inner_componentTest (N := 2) i q (fun j => e.val * (y j : ℝ)) (σ y).val,
      ← sensor_weight W k hk g u b a ν z h]
    change e.val^3 * (z e).val * q (position e y) * (σ y).val i =
      e.val^3 * (z e).val * (q (position e y) * (σ y).val i)
    rw [mul_assoc]
  exact ht.tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
end
