module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Return

/-! Transfer the projection of the fixed centered dipole to the
actual critical lattice row and compare its exponent with the
thermal exponent of this same cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
open Bond.Stationary (Sees connected connected_limit)
open NonGaussian (betaChi)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d e : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S} {u : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (h : Uniqueness.Realizes ν S p u Q)
    (hd : Bond.Detected Q Δ e) (r : Bond.Radial Q Δ μ)
    (J : E →ₗᵢ[ℝ] Magnetic r.K Δ) (he : ∀ x, Eigen (magneticExtension r.K) Δ d (J x))
include hν hp hb hd he

theorem sees (hs : source J ≠ 0) : Sees h d (source J) := by
  have hg := Leg.geometry hν hp hb h r
  have hc : 0 < ((2:ℝ)^d)^2 := by positivity
  refine ⟨_,half_pos hc,Eventually.frequently ?_⟩
  filter_upwards [eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))] with a ha
  have hu : a < 1 := ha.2.trans (by norm_num)
  have ht := connected_limit hν hS hp h (Bond.Stationary.axial_pos r)
    (hb.scales hν hp h.cluster hd) ha.1 hu
  have hi := Crossing.interior_real ha.1 hu
  rw [Bond.Singlet.read,Bond.Stationary.patterns r _ hi,Bond.Stationary.patterns r _ hi] at ht
  have hl := read r hg J he hs ha.1 ha.2
  have hh := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (half_lt_self hc) (sq_pos_of_pos (norm_pos_iff.mpr hs)))
    (Real.rpow_pos_of_pos ha.1 d)
  exact (ht.eventually_const_lt (hh.trans_le hl)).frequently.mono fun _ h' => h'.le

include h in
theorem floor (hs : source J ≠ 0) : e ≤ d :=
  (sees hν hp hb h hd r J he hs).floor hs hν hp hb hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
