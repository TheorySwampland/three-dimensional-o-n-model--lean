module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Endpoints
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Late
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! At each sufficiently large depth the original support, both endpoints and the common physical inversion use the same chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Precision.Visit (fine_mesh radius_lt border)
open Critical.Cut (box_subset)
open scoped Topology Classical

variable {κ : Type} {F G : Frame κ} {M : Projection.Registration.Model F}
    {H k m β N ℓ L r R : ℕ} {χ : Atlas.Resolution} {v : Site}

local notation "mesh₀" => Recovery.Letter.Bump.mesh

structure Sight (M : Projection.Registration.Model F) (G : Frame κ) (χ : Atlas.Resolution)
    (ℓ L β N k m R : ℕ) (v : Site) : Prop where
  contains : box L ⊆ box N
  small : Precision.Visit.radius L N < 1/2
  pitch : (mesh₀ N).val ≤ (Slot.scale G ℓ).val
  unit : ∃ p : ℤ, (mesh₀ N).val = G.period^p
  first : 2*(1/((χ.width k):ℝ)) + (mesh₀ N).val ≤ M.radius*(1/((χ.width k):ℝ))
  last : 2*(1/((χ.width (k-k)):ℝ)) + (mesh₀ N).val ≤ M.radius*(1/((χ.width (k-k)):ℝ))
  scaled : 16*(1/((χ.width k):ℝ)) ≤ (Precision.Visit.dilation G ℓ N).val
  cells : ∀ y : Atlas.Cell (χ.width k),
    ((box L).filter fun i => assign (χ.width_pos k) N i = y).card ≤ (box (β^3)).card
  invert : Nonempty (Lens.View F (Kelvin.anchor v N) (Kelvin.size m R N).val)

theorem sight (hβ : _root_.Odd β) (h₂ : 2 ≤ β) (hp : F.period = β)
    (hb : (χ.b:ℝ) = F.ratio.val^(r+1)) (he : G.period = F.period)
    (hH : ∃ p : ℤ, (mesh₀ H).val = F.period^p)
    (hN : χ.N = resolution H) (hr : M.radius = 24) (hℓ : 3 ≤ G.long*ℓ)
    (L m R : ℕ) (v : Site) :
    ∀ᶠ k in atTop, Sight M G χ ℓ L β (fineAt χ H β k) k m R v := by
  have hq := fine_top H χ h₂
  have hu : 0 < (Slot.scale G ℓ).val := (Slot.scale G ℓ).property
  have hj := jump_odd hβ hp hb
  filter_upwards [hq.eventually (eventually_gt_atTop L), hq.eventually (late F m R v),
    hq.eventually (fine_mesh.eventually (ge_mem_nhds hu))] with k hk ht hs
  have hV := box_subset hk.le
  have hL := radius_lt hk
  refine ⟨hV,hL,hs,fine_lattice hβ hp hb he hH k,present hβ h₂ hN hj hr k,
    terminal hβ h₂ hN hj hr k,?_,?_,ht⟩
  · rw [exact_grid hN hj]
    exact dilation hβ (he.trans hp) hℓ
  intro y
  refine fiber (χ.width_pos k) hV hL (border hV) ?_ y
  rw [exact_grid hN hj,Nat.cast_pow,fineAt,restored_resolution hβ,← resolution_step]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
