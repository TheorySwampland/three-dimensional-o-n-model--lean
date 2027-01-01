module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Scale

/-! Pay for the reverse equation on one finite interval of Taylor orders using the same local moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Real (exp exp_pos add_one_le_exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}

open Asymptotics WordJet
open Meet (window PositiveScale)
open Shift.Scale (Bounded Rapid panel radius factor)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Advance.Forward (span enough decays growth central_discount)
open Advance (panel_read)
open Actual.Update.Ring (Step)
open PowerSeries (coeff)
open scoped Topology

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R s:ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S s)
    {M B : ℕ} {E : ℝ}

include b hp ht ha hr in
theorem reverse_at (d : ℕ) :
    ∃ t P : ℕ, 2 ≤ t ∧ ∀ M : ℕ, 1 ≤ M → ∀ E ≥ (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {n : ℕ} (hn : n ≤ panel a M s) (hM : panel a M s ≤ S s),
      P*(1+n) ≤ panel a M s → ∀ g : Word A n → Direction,
      Posterior.Envelope (q s (R s)) d t (exp (window a s)) g →
      |coeff d (panel_read hκ hq F s x (R s) (hn.trans hM) g) -
        coeff d (panel_read hκ hq F s x (R s+1) hM
          (Posterior.reverse hκ hq hc Y F s x (R s) hn g))| ≤ tolerance a E s := by
  obtain ⟨t,P,ht₀,c,hc₀,h⟩ := Advance.reverse_bound b hp ht d
  obtain ⟨C,hC,h⟩ := h 1 one_pos
  refine ⟨t,P,ht₀,fun M hM E hE => ?_⟩
  have hx : Bounded l a (fun s => exp (window a s)) := by
    simpa only [one_mul] using Shift.Scale.positive l a zero_le_one
  have he := decays (j := id) ha hr hM
    (f := panel a M) (fun _ => (min_le_right ..).trans (Nat.div_le_self _ _)) hc₀
  have hh := ((Shift.Scale.constant ha hC.le).times he).mul hx
  filter_upwards [h,room_time ha hr hM,hh E hE] with s hs₁ hs₂ hs₃ x hx n hn hN hP g hg
  have h₀ := hs₁ x hx (R s) (by omega) hn hN hP (exp_pos _) hg
  rw [central_discount,mul_one] at h₀
  exact h₀.trans hs₃.2

include b hp ht ha hr in
theorem reverse_all (k : ℕ) :
    ∃ t P : ℕ, 2 ≤ t ∧ ∀ M : ℕ, 1 ≤ M → ∀ E ≥ (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {n : ℕ} (hn : n ≤ panel a M s) (hM : panel a M s ≤ S s),
      P*(1+n) ≤ panel a M s → ∀ d ≤ k, ∀ g : Word A n → Direction,
      Posterior.Envelope (q s (R s)) k t (exp (window a s)) g →
      |coeff d (panel_read hκ hq F s x (R s) (hn.trans hM) g) -
        coeff d (panel_read hκ hq F s x (R s+1) hM
          (Posterior.reverse hκ hq hc Y F s x (R s) hn g))| ≤ tolerance a E s := by
  choose t P ht₀ hw using reverse_at b hp ht ha hr
  let r := (range (k+1)).sup t
  let p := (range (k+1)).sup P
  have hm (d : ℕ) (hd : d ≤ k) : t d ≤ r := le_sup (mem_range_succ_iff.mpr hd)
  refine ⟨r,p,(ht₀ k).trans (hm k le_rfl),fun M hM E hE => ?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr
    (fun d _ => hw d M hM E hE)] with s he x hx n hn hN hP d hd g hg
  have hD : P d ≤ p := le_sup (mem_range_succ_iff.mpr hd)
  exact he d (mem_range_succ_iff.mpr hd) x hx hn hN
    ((Nat.mul_le_mul_right _ hD).trans hP) g (hg.mono hd (hm d hd) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
