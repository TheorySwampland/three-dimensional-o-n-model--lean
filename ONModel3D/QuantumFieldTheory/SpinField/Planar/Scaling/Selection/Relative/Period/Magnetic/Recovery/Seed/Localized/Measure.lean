module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Frame

/-! Read a packed central cylinder jointly with finitely many disjoint exterior letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass scale)
open Cylinder (extent)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Magnetic.Germ (specialize formal)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ ι A : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {F : Network.Flow.Frame κ} {q : ℝ} {k M n : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (η : Wide) (o : F.Tables) (y : (ι → ℝ) → Table.Map F.Tone)
    (hA : 1 ≤ F.protect) (h₀ : 0 < q) (hq : q < 1/2)
    (U : Values n (A → Mass F q)) (law : Letter.Pattern A → Jet ℂ n)

def Compares : Prop :=
  AnalyticAt ℝ y 0 →
  Initial.Place.Invariant F (fun w => specialize ψ (formal (fun z =>
    Network.Flow.value F.cost F.period_pos (F.put o η.width (y z)) η.width w))) →
  (∀ t : Letter.Pattern A, Local.read (Local.multiply n
    ((Cylinder.layout F t.1 h₀ hq).product η hA hq)
    (fun i => Local.letter U (t.2 (t.1.equivFin.symm i)))) (Local.openTest hn ψ hA hq η o y) = law t) →
  ∀ (D E : Finset Site) (H : (↥D → A) → Jet ℂ n) (j : ℕ)
    (hf : (scale F j).val * (extent D + q) ≤ q) (k : ℕ) (u : Fin k ≃ ↥E)
    (L : Layout F q q (k+1)), Disjoint D E → L.center 0 = 0 →
  (∀ i : Fin k, L.center i.succ = (L.scale 0).val • ((scale F j).val • embed (u i).val)) →
  (∀ i : Fin k, L.scale i.succ = L.scale 0 * scale F j) →
  ∀ z : ↥E → A,
    Local.read (Local.multiply n (L.product η hA hq)
      (Fin.cons (pack η hA hq U D j hf H) (fun i => Local.letter U (z (u i)))))
      (Local.openTest hn ψ hA hq η o y) = insertAt law H 0 ⟨E,z⟩

theorem reflects_open (hy : AnalyticAt ℝ y 0) :
    Reflects η (Local.openTest hn ψ hA hq η o y) (fun w => specialize ψ (formal (fun z =>
      Network.Flow.value F.cost F.period_pos (F.put o η.width (y z)) η.width w))) := by
  intro w
  have ht := (Local.direct_analytic hA hq η o _).comp hy
  rw [Local.openTest,scalar_germ hn ψ ht]
  exact congrArg (fun f => specialize ψ (formal f)) (funext fun z =>
    Cylinder.read_point hA hq η o (y z) w)

theorem compares : Compares hn ψ η o y hA h₀ hq U law := by
  intro hy hr hs D E H j hf k e L hd hL hc hl z
  let a := disjoint_zero hd
  let T := tap (Local.openTest hn ψ hA hq η o y)
  let G := square hq D j hf
  let Q := Cylinder.layout F (E ∪ StatisticalMechanics.move 0 D) h₀ hq
  have ha := grid_alignment a e L j hf h₀ hq
    (by rw [hL,map_zero,smul_zero]) (fun i => by rw [hc,smul_smul]; rfl) hl
  refine head_fusion a e (L.product η hA hq) (G.product η hA hq)
    (Q.product η hA hq) T T (Local.letter U) law H z (fun t => hs ⟨_,t⟩) ?_
  exact AlignHead.readout (order a e) L G Q _ ha hr
    (reflects_open hn ψ η o y hA hq hy) hA hq


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
