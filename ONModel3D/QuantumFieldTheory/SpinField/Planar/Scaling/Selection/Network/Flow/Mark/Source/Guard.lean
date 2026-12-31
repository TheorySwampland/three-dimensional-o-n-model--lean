module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Once
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Outlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Leg

/-! The positive margins on the fixed template words provide all separation hypotheses after substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {A B ε a b : ℝ} {s : Diagram.Shape} {x : Diagram.Data s} {w : Multiset (Cut.Atom s)}
    (τ : Spacing) (L : Space J →ₗ[J] J) (g : Cut.Key s κ → J)
    (Δ : ℝ) (c : κ → Eliminate.Label a b →₀ ℝ) (d : κ → Mobius.Table.Outside →₀ ℝ)

theorem distinct (hB : 0 < B) (he : 0 ≤ ε) (h : Geometry.Safe B ε x w) :
    Distinct (Cut.label τ B hB x) w := by
  refine ⟨h.nodup,fun u hu v hv huv => ?_⟩
  by_contra hn
  have ha := h.apart u hu v hv hn
  have hz : radius (0 : Point 2) = 0 := by simp [radius]
  rw [Cut.label_loc,Cut.label_loc] at huv
  rw [Geometry.Apart,huv,sub_self,hz] at ha
  exact ha.not_ge (mul_nonneg he (add_nonneg (Geometry.unit_pos hB x u).le
    (Geometry.unit_pos hB x v).le))

def program (A B : ℝ) (x : Diagram.Data s) :=
  (Cut.scheme Δ c d s).program A B x

theorem interior (hB : 0 < B) (hx : Diagram.Valid A B x)
    (hA : 2 ≤ A) (hAB : A^2 < B) (hb : b ≤ 1/4) :
    value L (token J ∘ Cut.label τ B hB x) g (program Δ c d A B x) ∈ inside J := by
  obtain ⟨ε,he⟩ := Geometry.margin c d
  exact state _ _ _ fun i => distinct τ hB he.positive.le ((he.program Δ hx hA hAB hb).free i)

theorem exterior (hB : 0 < B) (hx : Diagram.Valid A B x)
    (hA : 2 ≤ A) (hAB : A^2 < B) (hb : b ≤ 1/4)
    (q : Diagram.Leg s) (hq : (x.1 q).1 = 0) :
    ∃ V ∈ outside L, ∀ y, L (value L (replace (Cut.label τ B hB x) (.inl q) y)
      g (program Δ c d A B x)) = V y := by
  obtain ⟨ε,he⟩ := Geometry.margin c d
  refine outlet L g hq (once Δ c d hx (one_lt_two.trans_le hA) hAB q) ?_
  intro i t ht
  have hh := (he.program Δ hx hA hAB hb).factors i t ht
  cases t with
  | inl w => exact distinct τ hB he.positive.le hh
  | inr k => trivial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
