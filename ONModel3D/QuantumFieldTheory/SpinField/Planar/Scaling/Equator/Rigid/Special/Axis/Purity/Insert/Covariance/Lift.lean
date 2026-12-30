module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual

/-! Lift covariance of the vacuum vectors to covariance on the full
Hilbert space, both for dilation and for the magnetic stabilizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial
open Critical StatisticalMechanics NonGaussian
open Equator.Loop.Time
open Light.Plane (localNet nested_le origin Hilbert localNet_mono)
open Light.Symmetry (stabilizer mem_stabilizer)
open Equator.Plane.Bridge (Config)
open Axis.Dilation (Space Dilates)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation_vacuum)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology InnerProductSpace ContDiff

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW g.tends
local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "N" => localNet hν (nested_le U hW) g.tends

variable (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "G" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale

theorem cubic : Cubic (germ hW X) := by
  obtain ⟨C,hC,h⟩ := X.norm_bound hW
  refine ⟨C,hC,fun k a ha => ?_⟩
  rw [germ_op,norm_smul,phase_norm,one_mul]
  exact h k ha le_rfl le_rfl

set_option maxHeartbeats 900000 in
theorem lift_action {W₀ : ℝ → Motion H} (h₀ : Space G T W₀)
    {q : ℝ} (hq : 0 < q) {V : Motion H} (hv : V Ω = Ω)
    (hs : ∀ p v, V ((T).op p v) = (T).op (q • p) (V v))
    (hm : ∀ O, IsOpen O → conjugate V ((G).net.alg O) =
      (G).net.alg ((fun p : UniqueCFT.Geometry.Wedge.Point => q • p) '' O))
    (he : ∀ k a, 0 < a → V (X.value hW k a a Ω) = q^3 • X.value hW k (q*a) (q*a) Ω)
    (k : Fin 3) (a : ℝ) (ha : 0 < a) (v : H) :
    V ((germ hW X).op k a a v) = q^3 • (germ hW X).op k (q*a) (q*a) (V v) := by
  have hp (D : Set ℂ) (ho : IsOpen D) : planeNet (G).net D = N D :=
    (Trace.actual_grid hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale).plane ho
  have hf (p : ℝ × ℂ) : travel T p Ω = Ω := translation_vacuum hν hW g.tends (Radial.place p)
  refine extend (travel_shift T) (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) hf (space_regions h₀ hp) (localNet_mono hν (nested_le U hW) g.tends)
    (germ_local hW X) (germ_real hW X) (cubic hW X) hq (heat_ground hν hW g.tends hq hs)
    (maps_ground hp hq hm) hv ?_ k ha v
  intro i b hb
  rw [germ_op,germ_op,_root_.smul_apply,_root_.smul_apply,map_smul,he i b hb,smul_comm]

theorem dilates_of_vacuum {W₀ : ℝ → Motion H} (h₀ : Space G T W₀)
    {V : ℝ → Motion H} (hd : Dilates G T V)
    (he : ∀ s k a, 0 < a → V s (X.value hW k a a Ω) =
      Real.exp s^3 • X.value hW k (Real.exp s*a) (Real.exp s*a) Ω)
    (s : ℝ) (k : Fin 3) (a : ℝ) (ha : 0 < a) (v : H) :
    V s ((germ hW X).op k a a v) =
      Real.exp s^3 • (germ hW X).op k (Real.exp s*a) (Real.exp s*a) (V s v) :=
  lift_action hW X hn h₀ (Real.exp_pos s) (hd.vacuum s) (hd.translate s) (hd.image s) (he s) k a ha v

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {F : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π F
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))

local notation "J" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale

set_option maxHeartbeats 900000 in
theorem symmetric_of_vacuum {W₀ : ℝ → Motion H} (h₀ : Space G T W₀)
    (he : ∀ k a, 0 < a → X.value hW k a a Ω ∈ Set.range J)
    (k : Fin 3) (a : ℝ) (ha : 0 < a) :
    Radial.Symmetric N J ((germ hW X).op k a a) := by
  intro u v
  have m := Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν g.raw g.vanishing g.limit hn
    g.large hW g.speed g.scale
  have hs (p) (x : H) : u.val ((T).op p x) = (T).op ((1:ℝ) • p) (u.val x) := by
    rw [one_smul]
    exact translation_symmetric r hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale m p u x
  have hm (O) (ho : IsOpen O) : conjugate u.val ((G).net.alg O) =
      (G).net.alg ((fun p : UniqueCFT.Geometry.Wedge.Point => (1:ℝ) • p) '' O) := by
    simp only [one_smul,Set.image_id']
    exact stabilizer_region r hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale m u O ho
  have hu (i : Fin 3) (b : ℝ) (hb : 0 < b) :
      u.val (X.value hW i b b Ω) = (1:ℝ)^3 • X.value hW i (1*b) (1*b) Ω := by
    rw [one_pow,one_smul,one_mul]
    exact (mem_stabilizer.mp u.property).1 _ (he i b hb)
  simpa only [one_pow,one_smul,one_mul] using
    lift_action hW X hn h₀ one_pos (m.fixed u.property) hs hm hu k a ha v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance
end
