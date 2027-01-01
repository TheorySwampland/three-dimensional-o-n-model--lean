module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty


/-! Both the distinguished derivative and all other letters may be replaced in the physical probe modulo the common exterior kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Probe

open Network Network.Flow Module Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Classical Topology

variable {κ A : Type} {F : Network.Flow.Frame κ} {u : ℝ} {n k : ℕ} [Fintype A]
    (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (hu₀ : 0 < u)
    (U : Values n (A → Mass F u)) (w : Letter.Pattern A)
    (t : Values n (Table.Map (Flow.Slot.Local F u))) (L : Dual ℝ (Jet ℂ n))


open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {R : Family → Jet ℂ n}
    (hy : AnalyticAt ℝ y 0)
    (p : Full.Chart η (exteriorRead hn ψ hA hu η o y) R)
    (hr : Initial.Place.Invariant F R)

local notation "Ω" => openTest hn ψ hA hu η o y
local notation "K" => letterKernel (A := A) (exteriorRead hn ψ hA hu η o y)

include hy p hr

theorem replace {U V D E : Values n (A → Mass F u)}
    (hc : U - V ∈ K) (hd : D - E ∈ K) (i : Site) :
    insertion η hA hu hu₀ U w Ω L i D = insertion η hA hu hu₀ V w Ω L i E := by
  by_cases hi : i ∈ w.1
  · let j := w.1.equivFin ⟨i,hi⟩
    let B := (chamber F hu₀ w.1 0).layout hu
    have he := mem_kernel.mp (Level.slot p p hr B hA hu hc hd (labels w) j) _
      (Full.exterior_empty F u)
    rw [pair_sub,sub_eq_zero,Full.read_empty hA hu η o hn ψ hy,Full.read_empty hA hu η o hn ψ hy] at he
    rw [insertion_mem η hA hu hu₀ U w Ω L hi,insertion_mem η hA hu hu₀ V w Ω L hi,
      occupied_apply,occupied_apply]
    exact congrArg L he
  rw [insertion_out η hA hu hu₀ U w Ω L hi,insertion_out η hA hu hu₀ V w Ω L hi]
  rfl

theorem null_probe (i : Site) (D : Values n (A → Mass F u)) (hd : D ∈ K) :
    insertion η hA hu hu₀ U w Ω L i D = 0 := by
  have h₀ : U - U ∈ K := by rw [sub_self]; exact Submodule.zero_mem _
  rw [replace η hA hu hu₀ w L hy p hr h₀ (show D - 0 ∈ K by rwa [sub_zero]) i,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Probe
end
