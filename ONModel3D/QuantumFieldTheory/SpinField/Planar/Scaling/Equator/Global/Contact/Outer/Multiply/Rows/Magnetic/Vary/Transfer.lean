module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Vary.Table

/-! The finite atom comparison is uniform over all bounded coefficients on a fixed
digit region, including coefficients chosen using both cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Critical Filter MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time Scaling.Equator.Loop.Time.Light
open NonGaussian (betaChi)
open Recovery.Plane.Hole (Reading)
open Plane (Bit)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (D : ℕ → Finset Bit) (f : ∀ p : Index, Pattern (D p.1) → ℝ)
    (hb : ∀ p w, |f p w| ≤ 1) (ν : ProbabilityMeasure (SpinConfiguration 2))

def varyingPush : Ultra.sections Wave.Layer :=
  ⟨fun p => Light.Plane.restrict ν p ((varyingReading D f hb p).lattice ν),1,fun p =>
    (((Light.Plane.restrict ν p).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Light.Plane.restrict_bound ν p))).trans
        ((varyingReading D f hb p).norm_lattice_le_one ν)⟩

set_option maxHeartbeats 800000 in
theorem varying_push_wave {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ mesh U) :
    Ultra.vector V (varyingPush D f hb ν) = Ultra.vector V (varyingWave D f hb) := by
  apply Light.Plane.vector_of_row_error hV
  intro i
  have hi : ∀ᶠ p in mesh (pure i), p.1 = i := by
    rw [eventually_mesh,eventually_pure]
    simp
  have hlim : Tendsto (fun p : Index =>
      ∑ w : Pattern (D i), ‖Light.Plane.restrict ν p (Light.Plane.atom ν w) - Light.Plane.sampleAtom p w‖)
      (mesh (pure i)) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun (w : Pattern (D i)) _ => Light.Plane.atom_limit hν (pure i) w
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hi.mono fun p hp => ?_) hlim
  subst i
  change ‖Light.Plane.restrict ν p ((varyingReading D f hb p).lattice ν) -
    (varyingReading D f hb p).waveVector p‖ ≤ _
  rw [Reading.lattice,map_sum,Reading.waveVector_eq,← Finset.sum_sub_distrib]
  simp only [map_smul,← smul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb p w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
