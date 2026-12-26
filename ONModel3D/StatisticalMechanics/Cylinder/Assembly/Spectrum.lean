module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Count.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Heat
public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Result

/-! From uniform heat estimates to the spectrum, including the untruncated degree cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly

open Filter

variable {N : ℕ+} {β ρ : ℝ}

/-- Integer-time trace estimates with the positive spectral radius as vacuum value. -/
def Heat (N : ℕ+) (β ρ : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
    Uniformly N D (fun L _ R c p => TraceEstimate β ρ (Vacuum.lead N L β) c L R p r ε)

theorem counts (hρ : 0 < ρ) (ht : Heat N β ρ) :
    ∀ D : ℝ, 0 < D → ∀ u v : ℝ, u < v →
      u ∉ Set.range frequency → v ∉ Set.range frequency →
      Uniformly N D (fun L _ R c p =>
        WindowCount β ρ (Vacuum.lead N L β) c L R p u v) := by
  intro D hD u v huv hu hv
  exact Count.window (lead := fun L => Vacuum.lead N L β)
    (fun L _ _ => Vacuum.vacuum _ L _) (Rank.uniform_shift N hρ hD) (Energy.uniform N D)
    (ht D hD) huv hu hv

theorem spectrum (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (ht : Heat N β ρ) :
    HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) where
  vacuum L _ _ := Vacuum.vacuum N L β
  casimir _ _ hR := Casimir.exists_casimir hR
  trace := ht
  count := counts hρ ht
  coverage := Extension.coverage hβ (fun L _ _ => Vacuum.vacuum _ L _)
  singlet := Singlet.cluster hN (fun L _ _ => Vacuum.vacuum _ L _) (counts hρ ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly
end
