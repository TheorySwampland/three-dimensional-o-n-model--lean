module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward.Physical

/-! The actual forward expansion after substituting one chosen
representative at both ends of every edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts)
open Residual (next_slice subinterval scale_slice)

theorem forward (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (hδ : δ ≤ η) {M : ℕ} (he : Update.Forward.Result ν η hc r β hκ j M)
    (hB : 0 < B) :
    ∃ I : ℕ, ∀ {J : ℕ}, I ≤ J → ∀ {d b : ℝ} {u n : ℕ} {U H : Time → Layers A},
    0 < d → 0 < b →
    (∀ᶠ s in slice l y (B+1), Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s)) →
    ∃ e > (0:ℝ), ∃ v : ℕ, ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      ApproxShifts (hh (after s)) (positive (hq (after s)) hκ) (2*M) e
        (y s.1^(-(v:ℝ))) (y s.1^j)
        (fieldError hh hκ hq (H+U) s ht -
          summed (q (after s)) (terms hc hκ hq S j s
            (H s + U s,correction hκ hq p S (after s))).1) := by
  obtain ⟨I,L,hI,hL,he⟩ := he
  let o := Update.Clip.order (Update.Clip.length j) (2*M)
  refine ⟨I+M+o,?_⟩
  intro J hJ d b u n U H hd hb hU
  obtain ⟨d',hd',C,hC,hg⟩ := h.edges I hI B hB
  obtain ⟨a,ha⟩ := h.near (2*L) (by omega) B hB
  obtain ⟨e,h₀,v,ξ,hξ,he⟩ := he d' hd' C hC d hd b hb u a
  refine ⟨e,h₀,v,?_⟩
  have hy := scale_slice h.positive B
  filter_upwards [hg,ha,h.valid B hB,hU.filter_mono (subinterval h.positive (le_add_of_nonneg_right zero_le_one)),
    (next_slice h.positive B).eventually hU,hy.pos,hy.zero.eventually_le_const hξ]
    with s hg ha hv hu hu' hp' hs' ht
  obtain ⟨f,f',g,g',hf,hg,hv₀,hv₁⟩ := hg
  obtain ⟨L,P,O,hP,hO,hpo,hr⟩ := hv
  have hZ := hu.combined
  have hZ' := hu'.combined
  rw [hv₀] at hZ
  rw [hv₁] at hZ'
  have h₁ := he μ _ _ _ _ f f' g g' (H s + U s) (H (after s) + U (after s))
    hf hg P O hδ hP hO hpo hr _ hp' hs' ha hu.fixed
    (hu.total.mono (show max (2*I) o ≤ 2*J by omega) le_rfl le_rfl)
    (hZ.mono (by omega) le_rfl le_rfl) (hZ'.mono (by omega) le_rfl le_rfl)
  rw [terms,Polynomial.pieces,Prod.fst_sum]
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
