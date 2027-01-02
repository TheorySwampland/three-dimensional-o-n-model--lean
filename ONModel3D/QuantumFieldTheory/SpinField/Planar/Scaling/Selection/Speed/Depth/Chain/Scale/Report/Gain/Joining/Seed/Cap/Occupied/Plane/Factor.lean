module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Mesh

/-! The chosen periodic chart can follow every depth of a fixed pressure schedule and still approach zero mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Precision.Visit (fine_mesh)
open Lookup.Symmetry.Interval.Leg (power_top)
open scoped Topology Classical

variable {κ : Type} {F G : Frame κ} {b : ℝ} {M : Projection.Registration.Model F}
    {H k m β N : ℕ} {χ : Atlas.Resolution}

local notation "mesh₀" => Recovery.Letter.Bump.mesh

def fineAt (χ : Atlas.Resolution) (H β k : ℕ) := refineAt (refineAt H χ.b k) β 3

theorem refine_top (H : ℕ) (χ : Atlas.Resolution) :
    Tendsto (refineAt H χ.b) atTop atTop := by
  refine tendsto_atTop_mono ?_ (power_top χ.hb)
  intro n
  change (χ.b^n-1)/2 ≤ (width H * χ.b^n - 1)/2
  have h := Nat.le_mul_of_pos_left (χ.b^n) (width_pos H)
  omega

theorem fine_top (H : ℕ) (χ : Atlas.Resolution) (hβ : 2 ≤ β) :
    Tendsto (fineAt χ H β) atTop atTop := by
  refine tendsto_atTop_mono ?_ (refine_top H χ)
  intro n
  let j := refineAt H χ.b n
  have h := Nat.le_mul_of_pos_right (width j) (pow_pos (show 0 < β by omega) 3)
  change j ≤ (width j * β^3 - 1)/2
  unfold width at h ⊢
  omega

theorem refine_lattice {a : ℕ} (ha : _root_.Odd a) (ha' : (a:ℝ) = F.period^m)
    (hH : ∃ p : ℤ, (mesh₀ H).val = F.period^p) (k : ℕ) :
    ∃ p : ℤ, (mesh₀ (refineAt H a k)).val = F.period^p := by
  obtain ⟨p,hp⟩ := hH
  refine ⟨p-((m*k:ℕ):ℤ),?_⟩
  change (width (refineAt H a k):ℝ)⁻¹ = _
  change (width H:ℝ)⁻¹ = _ at hp
  rw [width_refine H ha,Nat.cast_mul,Nat.cast_pow,ha',← pow_mul,mul_inv_rev,mul_comm,
    hp,zpow_sub₀ F.period_pos.ne',zpow_natCast,div_eq_mul_inv]

theorem jump_odd (hβ : _root_.Odd β) (hp : F.period = β)
    (hb : (χ.b:ℝ) = F.ratio.val^(m+1)) :
    _root_.Odd χ.b := by
  have he : (χ.b:ℝ) = (β:ℝ)^(F.long*(m+1)) := by
    rw [hb,pow_mul,← hp]
    rfl
  have ht : χ.b = β^(F.long*(m+1)) := by exact_mod_cast he
  rw [ht]
  exact hβ.pow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
