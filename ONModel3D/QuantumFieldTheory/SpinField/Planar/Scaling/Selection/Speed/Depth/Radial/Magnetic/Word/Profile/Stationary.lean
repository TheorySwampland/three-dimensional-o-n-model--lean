module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Derive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Contact

/-! Recover stationary contact directly from the ordinary scalar
comparison at each fixed depth. The chosen analytic lift is only used
to identify the limiting coefficient on the stationary arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Filter Meet Meet.Weight Residue Residue.Restriction
open Network Finset Real
open scoped Topology
open Module
open UniqueCFT.Rigidity.Arc (scalar)

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {F : Flow.Frame κ} {A u : ℕ → ℝ} {N : ℕ → ℕ} {β C : ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {k : ℕ} {z : Table.Map F.Tone}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {f : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {raw : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ X}
    {G : ι → MvPowerSeries ι ℂ} {P : F.Tone → MvPowerSeries ι ℂ}
    {Z : (ι → ℝ) → Table.Map F.Tone}

def Compares (l : Filter ℕ) (F : Flow.Frame κ) (β : ℝ)
    (b : Basis ι ℝ X) (G : ι → MvPowerSeries ι ℂ)
    (p : ℕ → ℕ → F.Tone → X → WordJet.Direction)
    (P : F.Tone → MvPowerSeries ι ℂ) : Prop :=
  ∀ a : Terminal.Arc ι, IsLocalHom a → ∀ v : FormalMultilinearSeries ℝ ℝ X,
    v 0 = 0 → Fixed.Represents a (Fixed.chart b v) →
  ∀ k, (∀ i, ∀ j ≤ k, PowerSeries.coeff j (a (G i)) = 0) →
    ∀ z : Table.Map F.Tone, (∀ t, PowerSeries.coeff k (a (P t)) = (z t : ℂ)) →
      Estimates l F β p v k z

theorem stationary [l.NeBot] (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ t, P t - scalar (fun y => Z y t) ∈ forceIdeal G)
    (hf : ∀ j D, (Set.range fun t : Signal.Part F D => fun s => p s j t.val).Finite)
    (hC : 1 ≤ C) (hc : 1 ≤ F.cost) (hβ : 0 ≤ β)
    (ha : PositiveScale l u) (hr : Room l u A N)
    (hm : Layer.Matches l (Layer.chart F) A N (Layer.weigh F β (Arm.layers p)) f C)
    (he : ∀ i, Level l ((Layer.chart F).degree X i) A N
      (fun s => raw s i) (fun s j => f s j i))
    (h : Compares l F β b G p P) :
    Fixed.Stationary l b G (Z ∘ b.equivFunL) raw := by
  intro γ v hv h₀ a hlocal hv' m hm'
  have hz : AnalyticAt ℝ (Z ∘ b.equivFunL) 0 :=
    hZ.comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)
  obtain ⟨t,ht⟩ := expands_of_analytic (hz.comp_of_eq hv.analyticAt h₀)
  have hv₀ : v 0 = 0 := by
    ext
    rw [hv.coeff_zero,h₀]
    rfl
  refine ⟨t,ht,fun k hk => ?_⟩
  have hu (i : ι) (j : ℕ) (hj : j ≤ k) := hm' i j (hj.trans_lt hk)
  have hz' := Letter.Period.Magnetic.entry_coeff b hZ hI hv h₀ hlocal hv' ht hu
  exact (h a hlocal v hv₀ hv' k hu (t k) hz').limit hf hC hc hβ ha hr hm he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
