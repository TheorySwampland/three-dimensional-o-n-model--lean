module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Adjust

/-! The ordinary physical histories carry the normalized mixed difference after its one restricted transition. The original terminal bound is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset
open Precision.Partition (Objects)
open Turn
open Turn.Draw (Marked)
open scoped Classical

variable {m M j N : ℕ} {H q q' K K' ρ B x y : ℝ}
    {X V : Finset Site} {P : Objects}
    {u v : ℕ → Finset Site → ℝ}

open Translation.Packet (packets)
open Acceleration.Register (support)
open Turn.Draw (output)

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {E : ℕ → Objects} {G : ℕ → Finset Site → ℝ → ℝ → Prop}

open Stress.Fixed.Construction.Mesh.Root.Block (index)

def starting (G : ℕ → Finset Site → ℝ → ℝ → Prop) (x z : ℝ)
    (j : ℕ) (V : Finset Site) (a b : ℝ) :=
  (j = 0 ∧ V = ∅ ∧ a = x ∧ b = z) ∨ attenuated G j V a b


theorem Carried.first_switch (h : Carried A H E u N B G) (d : Discount ρ u v)
    (hN : 0 < N) (D : Objects) (f g : Marked → ℝ)
    (hx : x = ∑ p ∈ Draw.attached m H (E 0) (Finset.image (index 0 m) ((∅ : Finset Site) ∪ sites A 0)), Turn.Draw.price p.1 *
      ((∏ Y ∈ p.1, u 0 Y) * if p.1 ∈ packets H D then
        if X ⊆ Acceleration.Register.support p.1 then f p else 0 else 0))
    (hn : ∀ p ∈ Draw.attached m H (E 0) (Finset.image (index 0 m) ((∅ : Finset Site) ∪ sites A 0)), p.1 ∈ packets H D →
      G 1 ((Finset.image (index 0 m) ((∅ : Finset Site) ∪ sites A 0)) ∪ Draw.output m p.2) (f p) (g p)) :
    ∃ z : ℝ, Carried A H E v N B
      (starting G (x / ρ^X.card) z) := by
  let w := packetRatio ρ u v 0 X
  have h₀ := h.adjust d
  refine ⟨w Draw.empty * g Draw.empty,?_⟩
  constructor
  · intro V a b hv
    rcases hv with ⟨hh,_⟩|hv
    · exact (hN.ne' hh).elim
    exact h₀.finish V a b hv
  intro j hj V a b hv
  rcases hv with ⟨rfl,rfl,rfl,rfl⟩|hv
  · refine .inr ⟨D,fun p => w p * f p,fun p => w p * g p,rfl,?_,?_⟩
    · rw [hx,sum_div]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 ∈ packets H D
      · rw [ite_eq_left hp,ite_eq_left hp,mul_div_assoc,d.equalize]
      simp only [ite_eq_right hp,mul_zero,zero_div]
    intro p hP hD
    exact .inr ⟨w p,f p,g p,d.contraction 0 X p,hn p hP hD,rfl,rfl⟩
  rcases h₀.split j hj V a b hv with h₁|⟨D',f',g',hg,ha,hg'⟩
  · exact .inl h₁
  exact .inr ⟨D',f',g',hg,ha,fun p hP hD => .inr (hg' p hP hD)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
