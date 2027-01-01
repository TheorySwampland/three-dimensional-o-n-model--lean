module

public import UniqueCFT.Conformal.Radial.FactorGeometry
public import UniqueCFT.Analysis.Rigidity.Ward.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Kernel
import Mathlib.Analysis.Normed.Module.Connected

/-! The parameter domain for a fixed configuration omits only finitely many points. The separation condition is preserved on this whole connected set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

open UniqueCFT UniqueCFT.Rigidity UniqueCFT.Rigidity.Ward
open UniqueCFT.Rigidity.Profile (Config place separation)
open QFTInfra.Foundation (Point)

variable {ι E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} {K : Kernel ι E V} {x : Config ι} {b : Point 2}

def domain (x : Config ι) : Set (Point 2) := {b | ∀ i, 0 < specialDenom b (place x i)}

def moved (x : Config ι) (b : Point 2) : Config ι :=
  fun p => specialMap b (place x p.1) p.2

@[simp] theorem place_moved (x : Config ι) (b : Point 2) (i : ι) :
    place (moved x b) i = specialMap b (place x i) := rfl

@[simp] theorem moved_zero (x : Config ι) : moved x 0 = x := by
  funext p
  simp [moved,specialMap,specialDenom,sqLength,place]

theorem domain_zero (x : Config ι) : 0 ∈ domain x := by
  intro i
  simp [specialDenom,sqLength]

variable [Fintype ι]

theorem finite_poles (x : Config ι) : (domain x)ᶜ.Finite := by
  refine (Set.finite_range (fun i => Kelvin.inv (place x i))).subset ?_
  intro b hb
  by_contra hn
  apply hb
  intro i
  by_cases he : place x i = 0
  · simp [he,specialDenom,sqLength]
  rw [show specialDenom b (place x i) = specialDenom (place x i) b by
    rw [specialDenom,specialDenom,dotProduct_comm b,mul_comm (sqLength b)]]
  exact UniqueCFT.Radial.Factor.positive he fun h => hn ⟨i,h.symm⟩

theorem connected (x : Config ι) : IsConnected (domain x) := by
  have hd : 1 < Module.rank ℝ (Point 2) := by
    simp [Point]
  simpa using (finite_poles x).countable.isConnected_compl_of_one_lt_rank hd

theorem separated [DecidableEq ι] [Nontrivial ι] (hx : x ∈ (separation ι).region) (hb : b ∈ domain x) :
    moved x b ∈ (separation ι).region := by
  rw [Selection.Return.Local.Response.region_injective] at hx ⊢
  exact fun {i j} he => hx (specialMap_injective (hb i) (hb j) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
