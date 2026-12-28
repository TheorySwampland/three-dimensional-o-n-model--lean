module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Domain

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! The radial semigroup on the algebraic domain. A positive scale
preserves this domain even before completion. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

def UnitRadius (t : ℝ) : Prop := 0 < t ∧ t ≤ 1

theorem unit_one : UnitRadius 1 := ⟨one_pos,le_rfl⟩

theorem UnitRadius.mul (ht : UnitRadius t) (hs : UnitRadius s) : UnitRadius (t*s) :=
  ⟨mul_pos ht.1 hs.1, (mul_le_of_le_one_right ht.1.le hs.2).trans ht.2⟩

def UnitRadius.word (ht : UnitRadius t) (x : Word) : Word :=
  (x.good.shrink ht.1 ht.2).word x.label

def shrink (Δ : ℝ) (ht : UnitRadius t) : Raw →ₗ[ℝ] Raw :=
  lin (fun x => energy Δ x.length t • raw (ht.word x))

@[simp] theorem shrink_raw (Δ : ℝ) (ht : UnitRadius t) (x : Word) :
    shrink Δ ht (raw x) = energy Δ x.length t • raw (ht.word x) := lin_raw _ x

theorem shrink_one (Δ : ℝ) (p : Raw) : shrink Δ unit_one p = p := by
  have he : shrink Δ unit_one = LinearMap.id := by
    apply lin_eq
    intro x
    have hu : unit_one.word x = x := by
      cases x
      simp [UnitRadius.word, Good.word]
    rw [shrink_raw, energy_one, one_smul, hu, LinearMap.id_apply]
  exact DFunLike.congr_fun he p

def S (G : ScalarStressKernel 2 (Fin 2)) (Δ t : ℝ) : Raw →ₗ[ℝ] Space G Δ :=
  lin (orbit G Δ t)

theorem S_raw (G : ScalarStressKernel 2 (Fin 2)) (Δ t : ℝ) (x : Word) :
    S G Δ t (raw x) = orbit G Δ t x := lin_raw _ x

theorem S_one (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : S G Δ 1 = lift G Δ := by
  rw [S,orbit_one,lin_vector]

theorem lift_shrink (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (ht : UnitRadius t) (p : Raw) :
    lift G Δ (shrink Δ ht p) = S G Δ t p := by
  have he : (lift G Δ).comp (shrink Δ ht) = S G Δ t := by
    apply lin_eq
    intro x
    rw [LinearMap.comp_apply, shrink_raw, map_smul, lift_raw, vector_eq_state]
    exact (S_raw _ _ _ _).symm
  exact DFunLike.congr_fun he p

theorem S_shrink (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (ht : UnitRadius t) (hs : 0 < s) (p : Raw) :
    S G Δ s (shrink Δ ht p) = S G Δ (s*t) p := by
  have he : (S G Δ s).comp (shrink Δ ht) = S G Δ (s*t) := by
    apply lin_eq
    intro x
    rw [LinearMap.comp_apply, shrink_raw, map_smul, S_raw, S_raw]
    change energy Δ x.length t • (energy Δ x.length s •
        state G Δ x.label (s • t • x.point)) =
      energy Δ x.length (s*t) • state G Δ x.label ((s*t) • x.point)
    rw [smul_smul,smul_smul,energy_mul Δ _ hs ht.1,mul_comm (energy _ _ t)]
  exact DFunLike.congr_fun he p

theorem S_inner (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t) (hs : UnitRadius s)
    (p q : Raw) : ⟪S G Δ t p, S G Δ s q⟫_ℝ = ⟪lift G Δ p, S G Δ (t*s) q⟫_ℝ := by
  rw [← lin_vector, S,S,S,lin_combine,lin_combine,lin_combine,lin_combine]
  exact combine_inner hc _ _ _ _ ht.1 ht.2 hs.1 hs.2

theorem S_symm (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t)
    (p q : Raw) : ⟪S G Δ t p, lift G Δ q⟫_ℝ = ⟪lift G Δ p, S G Δ t q⟫_ℝ := by
  simpa only [S_one,mul_one] using S_inner hc ht unit_one p q

theorem S_contract (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (p : Raw) : ‖S G Δ t p‖ ≤ ‖lift G Δ p‖ := by
  rw [← lin_vector,S,lin_combine,lin_combine]
  exact contraction hc hb _ _ ht.1 ht.2

theorem S_controlled (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) : Controlled G Δ (S G Δ t) :=
  ⟨1,fun p => (S_contract hc hb ht p).trans_eq (one_mul _).symm⟩

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
