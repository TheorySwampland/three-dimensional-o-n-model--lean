module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Phase
import Mathlib.Tactic.Ring

/-! The same normalized density covers the bulk and the two families of shells. The incident period is recovered at each individual center before integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network MeasureTheory
open Network.Flow (Wide Frame Hulled Sphere Tuning)
open Fold.Time (Margin extent measurable_extent)
open Real (exp log)
open scoped Topology _root_.Ring Classical

variable {κ ι : Type} {F : Frame κ} {δ θ : ℝ}
    {r : ℕ} {o : F.Tables} {α u : Wide}

open Chart.Phase (geometric along)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {V : Flow.Family → ℝ} {s : F.Solvable ι N r o V}

local notation "G₀" => Fin r → ℝ
local notation "V₀" => (Fin r → ℝ) →L[ℝ] Table.Map Hulled

def layer (h : Margin F δ) (s : F.Solvable ι N r o V) (α : Wide) (T : F.Tables) : Layers Hulled r :=
  slot h α ((Time.density s h.unit h.arm).map T)

def value (h : Margin F δ) (s : F.Solvable ι N r o V) (α u : Wide) (θ : ℝ) (T : F.Tables) : V₀ :=
  evaluate (Time.discount F δ) θ (layer h s α T) (Boundary.phase s α u T)

theorem value_analytic (h : Margin F δ) (data : s.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (value h s α u θ) o :=
  evaluate_analytic (Time.discount F δ) ht
    (compose_layer (Time.density s h.unit h.arm).analytic (slot h α))
    (Boundary.phase_analytic s hα) (Boundary.phase_zero data hα)

theorem layer_entry (h : Margin F δ) (s : F.Solvable ι N r o V) (α : Wide)
    (T : F.Tables) (j : ℤ) (x : G₀) (p : Hulled) :
    phaseEntry Hulled r (Time.discount F δ) j (layer h s α T) x p =
      ∑ i, x i * ((Time.discount F δ)^j.natAbs * (compensate F δ p *
        (Time.density s h.unit h.arm).map T (α,j,p.1,p.2,i))) := by
  rw [phaseEntry_apply]
  rfl

theorem value_sum (h : Margin F δ) (data : s.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) :
    ∀ᶠ T in 𝓝 o, ∀ (x : G₀) (p : Hulled),
      HasSum (fun j => phaseEntry Hulled r (Time.discount F δ) j (layer h s α T)
        (along (1+Boundary.phase s α u T) j x) p) (value h s α u θ T x p) := by
  have hm := (Boundary.phase_analytic s hα).continuousAt.tendsto
  rw [Boundary.phase_zero data hα] at hm
  have hs : θ ∈ Set.Ioo (0:ℝ) 1 := ⟨h.unit.1.trans ht.1,ht.2⟩
  filter_upwards [hm.eventually (recover_near _ hs)] with T he x p
  exact evaluate_sum h.unit ht.1 _ he.1 he.2 x p

theorem base_entry (h : Margin F δ) (s : F.Solvable ι N r o V) (α : Wide)
    (T : F.Tables) (i : Fin r) (p : Hulled) :
    base Hulled r (Time.discount F δ) (layer h s α T) (Pi.single i 1) p =
      exp (-(δ*extent F p)) * s.density.map T (α,p.1,p.2,i) := by
  have ht := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ) : Fin r → ℝ)).hasSum
    (base_sum h.unit (layer h s α T) p)
  refine ht.unique ((((Time.density s h.unit h.arm).sum T α (p.1,p.2,i)).mul_left
    (exp (-(δ*extent F p)))).congr_fun fun j => ?_)
  change phaseEntry Hulled r (Time.discount F δ) j (layer h s α T) (Pi.single i 1) p = _
  rw [phaseEntry_single,layer,slot_apply,compensate]
  change _ = exp (-(δ*extent F p)) * ((Time.discount F δ)^j.natAbs *
    ((Time.discount F δ)^(F.octave p.2.2.val).natAbs)⁻¹ *
    (Time.density s h.unit h.arm).map T (α,j,p.1,p.2,i))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
