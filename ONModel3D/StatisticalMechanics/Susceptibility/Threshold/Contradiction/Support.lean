module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Seed
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Calibration
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Lattice

/-! The physical support of the reference average. The window width is
a fixed integer multiple of the mesh. Its two legs therefore stay in a
single compact set away from the diagonal, including all cubic images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

open PhaseDiagram QuantumFieldTheory.SpinField
open Decay.Tensor (point point_apply)
open Critical Planar.Scaling Thermal
open Bond.Single.Outer (seed seed_windows)
open Bond.Single.Germ (supportPair mem_sites)
open Infrared (Cubic)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

abbrev Label := Σ _ : Cubic, Site × Site

def labels (a : Spacing) : Finset Label :=
  Finset.univ.sigma fun γ => supportPair a (seed_windows.inner.admissible.rotate γ)

def place (R : ℕ) (j : Label) : Direction.Point × Direction.Point :=
  (point R j.2.1,point R j.2.2)

private def convert (T : ℕ) (x : Fin 3 → ℝ) : Direction.Point :=
  (T:ℝ) • WithLp.toLp 2 x

private def region (T : ℕ) : Set (Direction.Point × Direction.Point) :=
  ⋃ γ : Cubic, (Prod.map (convert T) (convert T)) ''
    (tsupport ⇑(seed.rotate γ).1 ×ˢ tsupport ⇑(seed.rotate γ).2)

private theorem convert_grid {T R : ℕ} (hT : 0 < T) (hR : 0 < R) (x : Site) :
    convert T (latticePoint (reciprocal (T*R) (Nat.mul_pos hT hR)).val x) = point R x := by
  ext k
  change (T:ℝ) * (((↑(T*R) : ℝ))⁻¹ * (x k : ℝ)) = (x k : ℝ) / R
  rw [Nat.cast_mul]
  field_simp

theorem support {T : ℕ} (hT : 0 < T) :
    ∃ K : Set (Direction.Point × Direction.Point), IsCompact K ∧
      (∀ p ∈ K, p.1 ≠ p.2) ∧ ∀ R : ℕ, ∀ hR : 0 < R,
      ∀ j ∈ labels (reciprocal (T*R) (Nat.mul_pos hT hR)), place R j ∈ K := by
  refine ⟨region T,?_,?_,?_⟩
  · have hc : Continuous (convert T) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).const_smul (T:ℝ)
    refine isCompact_iUnion fun γ => ?_
    have ha := seed_windows.inner.admissible.rotate γ
    exact ((show IsCompact (tsupport ⇑(seed.rotate γ).1) from ha.1.1).prod ha.2.1).image
      (hc.prodMap hc)
  · intro p hp
    obtain ⟨γ,q,hq,rfl⟩ := Set.mem_iUnion.mp hp
    intro he
    have eq : q.1 = q.2 := by
      funext k
      exact mul_left_cancel₀ (Nat.cast_pos.mpr hT : (0:ℝ) < T).ne'
        (show (T:ℝ) * q.1 k = (T:ℝ) * q.2 k from congrArg (fun p : Direction.Point => p k) he)
    exact Set.disjoint_left.mp (seed_windows.inner.rotate γ).disjoint hq.1 (eq.symm ▸ hq.2)
  · intro R hR j hj
    obtain ⟨hx,hz⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hj).2
    refine Set.mem_iUnion.mpr ⟨j.1,(_, _),⟨subset_closure ((mem_sites _ _).mp hx),
      subset_closure ((mem_sites _ _).mp hz)⟩,?_⟩
    exact Prod.ext (convert_grid hT hR j.2.1) (convert_grid hT hR j.2.2)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction
end
