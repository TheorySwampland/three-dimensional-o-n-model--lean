module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Compare.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Prepare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a symmetric representative of the field difference, with the moment requested by the interior comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Compare

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap (Trial Setting Uniform excess)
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

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts NormLE)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
variable {i : ℕ}

theorem initial (hy' : PositiveScale l y) (z : Trial hc β hκ l y hq hh S V G Z j)
    (g : Signed hc β hκ l y hq hh S H F T j) :
    ∃ k : ℕ, Match l y hh S V H G F 4 k := by
  obtain ⟨k,hk,hg⟩ := g.small
  obtain ⟨k',_,hz⟩ := z.small
  refine ⟨max k' k,hk.trans (le_max_right ..),fun B hB => ?_⟩
  have hy := scale_slice hy' B
  have he : ∀ᶠ s in slice l y B, y s.1^7+y s.1^7 ≤ y s.1^4 := by
    simpa only [two_mul] using absorb_nat hy (by decide : 4 < 7) 2
  constructor
  · obtain ⟨a,ha⟩ := small_row hy' hz hB
    obtain ⟨b,hb⟩ := small_row hy' hg hB
    refine ⟨max a b,?_⟩
    filter_upwards [ha,hb,he,hy.pos] with s ha hb he hp
    exact (subtract (ha.mono (by positivity) (le_max_left _ _) (le_max_left _ _) le_rfl)
      (hb.mono (by positivity) (le_max_right _ _) (le_max_right _ _) le_rfl)).mono
      (by positivity) le_rfl le_rfl he
  intro J hJ
  obtain ⟨c,hc',hv⟩ := (hz B hB).field (2*J) (by omega)
  obtain ⟨d,hd,hd'⟩ := (hg B hB).field (2*J) (by omega)
  have hmin := lt_min hc' hd
  refine ⟨min c d,hmin,1,one_pos,0,?_⟩
  filter_upwards [hv,hd',he] with s hv hd' he
  have h₀ : Rep (hh s) J (min c d) (y s.1^7) 1 (y s.1^(-((0:ℕ):ℝ))) (summed (q s) (V s)) := by
    refine ⟨V s,hv.mono le_rfl (min_le_left ..) le_rfl,?_⟩
    have hx := Chain.Scale.Report.Gain.Carrier.Tier.constant_shifts
      (d := 1) (hh s) (by omega : 1 ≤ 2*J) 0
    rw [zero_smul] at hx
    rw [sub_self,Nat.cast_zero,neg_zero,Real.rpow_zero]
    exact hx.mono le_rfl le_rfl zero_le_one
  have h₁ := h₀.sub (by omega) hmin (hd'.mono le_rfl (min_le_right _ _) le_rfl)
  exact h₁.mono le_rfl le_rfl he le_rfl le_rfl


theorem select (h : Setting ν δ hc β l y q S)
    (z : Trial hc β hκ l y hq hh S V G Z j) (g : Signed hc β hκ l y hq hh S H F T j)
    (e : Match l y hh S V H G F n k)
    (hn : 4 ≤ n) (J : ℕ) (hJ : 2 ≤ J) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∃ U : Time → Layers A,
    ∀ᶠ s in slice l y B, Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s) := by
  obtain ⟨d,hd,b,hb,u,he⟩ := (e.2 B hB).2 J hJ
  obtain ⟨_,_,hs'⟩ := g.small
  obtain ⟨c,hc',hg⟩ := (hs' B hB).field (2*J) (by omega)
  obtain ⟨_,_,hv'⟩ := z.small
  obtain ⟨a,ha,hv⟩ := (hv' B hB).field (2*J) (by omega)
  let P (s : Time) := Choice β (hh s) J n (min c d) b u (y s.1) (V s) (H s)
  refine ⟨min c d,lt_min hc' hd,b,hb,u,fun s => Classical.epsilon (P s),?_⟩
  have hy := scale_slice h.positive B
  filter_upwards [he,hg,hv,z.symmetric B hB,h.step le_rfl B hB,g.symmetric B hB,hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (show 1 < 4 by decide) 2] with s he hg hv h₂ hs hi hp' hu ht
  have h₁ := hs.2.1
  have h₃ : Decays (q s) (2*J) a (y s.1^7) (V s) := hv
  have hq' := positive (hq s) hκ
  have hh' : Decays (q s) (2*J) c (y s.1^7) (H s) := hg
  obtain ⟨U,hU,hs',hz⟩ := he.project h₁ h.respects hq' (by omega) hd hb (by
    rw [map_sub,Residual.fixed hq' (by omega) ha h₁ h.respects h₃ h₂,
      Residual.fixed hq' (by omega) hc' h₁ h.respects hh' hi])
  have h₄ := hU.mono le_rfl (min_le_right c d) le_rfl
  have h₅ := hh'.mono le_rfl (min_le_left c d) le_rfl
  refine Classical.epsilon_spec (p := P s) ⟨U,hs',h₄,h₅,?_,Residual.invariant_sum hi hs',hz,?_⟩
  · rw [two_mul,pow_one] at ht
    exact (Residual.sum_layers (by omega) h₅ h₄).mono le_rfl le_rfl
      ((add_le_add (pow_le_pow_of_le_one hp'.le hu (by decide : 4 ≤ 7))
        (pow_le_pow_of_le_one hp'.le hu hn)).trans ht)
  rw [Residual.summed_add (by omega) (lt_min hc' hd) h₅ h₄,sub_add_eq_sub_sub]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Compare
end
