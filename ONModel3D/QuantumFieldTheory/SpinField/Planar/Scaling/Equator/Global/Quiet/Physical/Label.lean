module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Tauto

/-! All four readings and the unmeasured base must be regular at
the same ratio. A countable set of slit widths suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Cross (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (F G : ℝ → Set ℂ) (e : ℝ) (κ : ℝ) :=
  Regular Ω M (fun s => east (F s) (e*s)) (fun s => west (G s) (e*s)) κ

def ReadyAt (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (F G : ℝ → Set ℂ) (e κ : ℝ) : Prop :=
  Cross Ω M F G e κ ∧ Cross Ω M (F ⊓ G) G e κ ∧
    Cross Ω M F (F ⊓ G) e κ ∧ Cross Ω M (F ⊓ G) (F ⊓ G) e κ ∧
    Probed Ω M (fun s => retain (F s ∩ G s) (e*s)) κ

def Label (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (F G : ℝ → Set ℂ) (κ : ℝ) : Prop :=
  ∀ e : ℚ, ReadyAt Ω M F G e κ

theorem label_exceptional (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (F G : ℝ → Set ℂ) :
    {κ | ¬ Label Ω M F G κ}.Countable := by
  have h (e : ℚ) : {κ | ¬ ReadyAt Ω M F G e κ}.Countable := by
    have h₁ (A B : ℝ → Set ℂ) : {κ | ¬ Cross Ω M A B e κ}.Countable :=
      exceptional Ω M _ _
    have h₂ := probe_exceptional Ω M (fun s => retain (F s ∩ G s) ((e:ℝ)*s))
    refine ((h₁ F G).union ((h₁ (F ⊓ G) G).union ((h₁ F (F ⊓ G)).union
      ((h₁ (F ⊓ G) (F ⊓ G)).union h₂)))).mono ?_
    intro κ hκ
    simp only [mem_ofPred_eq,ReadyAt,mem_union] at *
    tauto
  refine (countable_iUnion h).mono ?_
  intro κ hκ
  by_contra hh
  exact hκ fun e => Classical.byContradiction fun h' => hh (mem_iUnion.mpr ⟨e,h'⟩)

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ}
    {S : Finset Sweep.Site → ℝ} {F G : ℝ → Set ℂ} {e κ : ℝ}

theorem Cross.limit (hc : Cross Ω M F G e κ) (h : Curve.PairTransfer S N Ω M)
    (hN : ∀ n, 0 < N n) (hs : Submodular S) (hf : Nested F) (hg : Nested G)
    (he : 0 < e) (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Tendsto (fun n => mutualCost S (magnify (N n) (east (F κ) (e*κ)))
      (magnify (N n) (west (G κ) (e*κ)))) atTop
      (𝓝 (UniqueCFT.Entropy.PulseWord.Algebra.mutualInfo Ω
        (M (east (F κ) (e*κ))) (M (west (G κ) (e*κ))))) :=
  pair_limit (A := fun s => east (F s) (e*s)) (B := fun s => west (G s) (e*s))
    (κ := κ) h hN hs (hf.pos he) (hg.neg he)
    ⟨hκ,half_gap _ _ (mul_pos he (zero_lt_one.trans hκ.1))⟩ hc
    (east_window (hf.window hκ) _) (west_window (hg.window hκ) _)
    Subset.rfl Subset.rfl subset_closure subset_closure

theorem ReadyAt.upper (hc : ReadyAt Ω M F G e κ) (h : Curve.PairTransfer S N Ω M)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hf : Nested F) (hg : Nested G)
    (he : 0 < e) (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Curve.UpperAt S N Ω M (retain (F κ ∩ G κ) (e*κ)) :=
  hc.2.2.2.2.upper h hΩ hm (((hf.inter hg).pos he).union ((hf.inter hg).neg he)) hκ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
