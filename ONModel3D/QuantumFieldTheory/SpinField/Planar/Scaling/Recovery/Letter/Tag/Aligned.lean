module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Block

/-! Translation consistency and signed color covariance for
the transmitted marginal alone imply the exact hypotheses on
the two letter means used by the magnetic comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open StatisticalMechanics PhaseDiagram
open Layer.Match
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root
open Block (center)
local notation "Ω" => SpinConfiguration 2

def Color.Acts (g : Color) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) : Prop :=
  ∀ x (j : Fin 2), U x j = g.value j (x (g.perm j))

def Color.flip (i : Fin 2) : Color := ⟨Equiv.refl _,fun j => decide (i = j)⟩

def Color.swap (i j : Fin 2) : Color := ⟨Equiv.swap i j,fun _ => false⟩

theorem Color.flip_acts (i : Fin 2) : (Color.flip i).Acts (toggle i) := by
  intro x j
  refine (toggle_apply i j x).trans ?_
  change _ = if decide (i = j) then -x j else x j
  by_cases h : i = j
  · exact (ite_eq_left h).trans (ite_eq_left (decide_eq_true h)).symm
  exact (ite_eq_right h).trans (ite_eq_right (mt of_decide_eq_true h)).symm

theorem Color.swap_acts (i j : Fin 2) : (Color.swap i j).Acts (exchange i j) := by
  intro x k
  change x (Equiv.swap i j k) = _
  rfl

variable {A : Type} [Fintype A] {L : ℕ} {P : Sensor (A × Bits) 0 L}

/-- The width is recorded separately so that iterating ordinary
probability tables does not require transports between sensors. -/
structure Aligned (L : ℕ) (X : Ω → Site → Law (A × Bits)) : Prop where
  continuous : ∀ i b, Continuous fun σ => (marginal (X σ i)).mass b
  translated : ∀ σ i, marginal (X σ i) = marginal (X (shift (center 0 L i) σ) 0)
  rotated : ∀ g : Color, ∀ U, g.Acts U → ∀ σ i,
    g.Carries (marginal (X σ i)) (marginal (X (rotateConfig U σ) i))

def average (P : Sensor (A × Bits) 0 L) (j : Fin 2) (σ : Ω) :=
  (P.read σ 0).mean (mark j)

theorem Aligned.marker (h : Aligned L P.read) : Draw.Marker P mark (average P) where
  bounded j a := (abs_mark j a).le
  translated σ i j := by
    rw [average,marginal_mean,marginal_mean,h.translated]

theorem Aligned.vector (h : Aligned L P.read) : VectorTest (box L) (average P) where
  flip i j σ := by
    rw [average,average,marginal_mean,marginal_mean,
      (h.rotated _ _ (Color.flip_acts i) σ 0).mean]
    simp only [Color.value,Color.flip,decide_eq_true_eq,Equiv.refl_apply]
  swap i j σ := by
    rw [average,average,marginal_mean,marginal_mean,
      (h.rotated _ _ (Color.swap_acts i j) σ 0).mean]
    simp only [Color.value,Color.swap,Bool.false_eq_true,ite_false,Equiv.swap_apply_left]
  continuous j := by
    change Continuous (fun σ => (P.read σ 0).mean (mark j))
    simp_rw [marginal_mean,Law.mean]
    exact continuous_finsetSum _ fun b _ => (h.continuous 0 b).mul continuous_const
  support j σ τ ht := by
    have he : P.read σ 0 = P.read τ 0 := by
      ext a
      apply P.support 0 a
      intro x hx
      apply ht
      change x ∈ Block.tile 0 L 0 at hx
      rwa [Block.tile,center,smul_zero,zero_add,Block.mem_move_box,sub_zero,← Critical.mem_box_norm] at hx
    rw [average,average,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
