module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Chart

/-! A reflected family is supplied by following each compact
quadrant test through the smaller disk charts. Its normalized
power bound is needed only one generator at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Filter Real Set Metric MeasureTheory
open Planar.Recovery.Plane (space)
open Level.Even.Sign (antipode)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c Δ : ℝ} {k : Keeps Q antipode} {d : Law Q c Δ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {U : Motion H} {S : Set H}
    {p : ℂ} {R q : ℝ}

abbrev Quadrant (Q : FieldLaw 2) (c : ℝ) := {a : Test Q c // a.Good (π/2)}

structure Path (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (U : Motion H)
    (S : Set H) (d : Law Q c Δ) (k : Keeps Q antipode) (p : ℂ) (R q : ℝ) where
  base : Chart (M (ball p R)) Ω U S d k
  atScale : Quadrant Q c → ℝ → Quadrant Q c
  first : ∀ a, atScale a 1 = a
  shared : ∀ s ∈ Ioc (0:ℝ) 1, ∃ r : Chart (M (ball p (s*R))) Ω U S d k,
    ∀ a : Quadrant Q c, base.embed (part k (a.val.turn d.tilts a.property).wave) =
      r.embed (part k ((atScale a s).val.turn d.tilts (atScale a s).property).wave)
  mild : ∀ a, Gap.Mild (fun s => part k (atScale a s).val.wave) q
  mirror : ∀ a b, Gap.Reflects (fun s => part k (atScale a s).val.wave)
    (fun s => part k (atScale b s).val.wave)

namespace Path

variable (v : Path M Ω U S d k p R q)

def samples := Set.range fun a : Quadrant Q c =>
  fun s => v.base.embed (part k (v.atScale a s).val.wave)

theorem family : Gap.Family v.samples q := by
  constructor
  · rintro _ ⟨a,rfl⟩
    obtain ⟨C,hC⟩ := v.mild a
    exact ⟨C,fun s hs => (v.base.embed.norm_map _).trans_le (hC s hs)⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ s hs
  rw [v.base.embed.inner_map_map,v.base.embed.inner_map_map]
  exact v.mirror a b s hs

theorem frame (m : Seamless M) (hΩ : ‖Ω‖ = 1) (hr : 0 < R) :
    Gap.Frame M Ω p R q v.samples := by
  refine ⟨v.family,v.base.cyclic,v.base.dual,?_⟩
  intro s hs B hB hn
  obtain ⟨r,he⟩ := v.shared s hs
  have hi : M (ball p (s*R)) ≤ M (ball p R) :=
    m.planar.isotone (ball_subset_ball (mul_le_of_le_one_left hr.le hs.2))
  refine ⟨_,v.base.contract r hΩ hB hn,?_⟩
  rintro _ ⟨a,rfl⟩
  simp only [v.first]
  exact v.base.match_test r hB hi _ _ a.property (v.atScale a s).property (he a)

theorem contains : ∀ z ∈ generators v.base.embed c, center Ω U z ∈ Gap.initial v.samples := by
  refine generate d.conformal v.base.angular isClosed_closure _ ?_
  intro a ha
  rw [part_map k U v.base.unit (v.base.sign a)]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨_,⟨(⟨a,ha⟩ : Quadrant Q c),rfl⟩,by simp only [v.first]⟩

end Path
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
