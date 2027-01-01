module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Lower.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Allowance

/-! Use the native estimate at the highest requested order for all coefficients, with a common reparametrized potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset Filter Real Reference Meet
open Meet.Weight (actual)
open Meet.Taylor (table)
open Shift.Scale (panel)
open Recovery.Letter (Word)
open Actual.Jet (Fields Laws)
open Meet.Reading (positive)
open WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ} {hq : ∀ s i, Lower (q s i) κ}
    {Y : Fields X q} {R S : ℕ → ℕ} {F : Laws A X S} {k B r : ℕ}
    {l g : Filter ℕ} {a w J : ℕ → ℝ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Meet.Trajectory (layer Growth)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Marginal

variable [Nonempty A]
    {N m : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {r₀ : ℝ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {hh : ∀ s i, Homogeneous (q s i)} {hs : ∀ s, N ≤ S s}
    {sol : Jet.Solvers q S X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    (b : Jet.Series g R β hc hκ hq hh D hN hs u sol r₀ Y F)

open PowerSeries
open Word.Survey (innerSheet)
open Shift.Scale (radius factor)

include b in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem recover {p : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    (hp : ∀ s i V y, 0 < entries (p s i) V y)
    (hw : Horizon.Wide g l w J a R S)
    (ht : Growth l (fun s => layer (T s)))
    (hm : ∀ B : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      i.natAbs ≤ actual w J s → q (move i s) (R (move i s)) = p s i)
    (hu : Links l a (actual w J) U hκ hq R F T)
    (hn : ∀ n, Native g hκ hq R Y F n)
    (hz : BaseRow l (actual w J) p U) (hd : Integrability.Whole l a (actual w J) p U)
    (hsc : Shift.Screened l (actual w J) p hp)
    (hom : ∀ s i, Homogeneous (p s i)) (hU : ∀ i, Lattice.Compatible (U i)) :
    Small l a (actual w J) p hp U (Field.actual hκ hq R Y u T) := by
  obtain ⟨c,hc,C₀,hC₀,hsc⟩ := hsc
  intro k B hB M
  obtain ⟨r,hr,ha⟩ := simultaneous hn hw B k
  have hr' : 2 ≤ Shift.order k r := by
    unfold Shift.order
    exact (show 2 ≤ 4*(r+32) by omega).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))
  obtain ⟨d,hd₀,C,hC,hf⟩ := Field.real b hw.active ht hw.position k B _ hr'
  obtain ⟨D',_,he⟩ := relative_bound hw.active hp hz hd B k
  have hD := hC.le.trans (le_max_left C D')
  let H := Field.actual hκ hq R Y u T k
  have hfit := hw.bounded_fit (Shift.Scale.panel_bound hw.active (B+1)) B
  have low (j : ℕ) (hj : j ∈ range (k+1)) :
      ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
        i.natAbs ≤ actual w J s → (i+1).natAbs ≤ actual w J s → ∀ x : X, ‖x‖ ≤ 1 →
        let n := radius a B s
        let P := table (p s i) (hp s i) (box (4*n))
        ∀ f : Word A (2*n) → ℝ, (∀ y, |f y| ≤ 1) →
        |coeff j (Ancestor.reading P (relative (p s i) (U i) s x (box (4*n)))
          (centeredTest P (curtain n) (Marginal.weight (H s i x) (4*n))
            (fun y => PowerSeries.C (f (innerSheet n y)))))| ≤ a s^M := by
    obtain ⟨P,hP⟩ := Shift.Scale.allowance hw.active hB hC₀.le hc hd₀ hD j (B+1) M
    obtain ⟨p',hp'⟩ := precision hw.active k P
    filter_upwards [ha p',hp',hfit,hm B,hu k B,hw.active.large,hf,he,nodes hw.active ht k B,
      hsc,Shift.Scale.room hw.active hB le_rfl,hP]
      with s ha hp' hfit hm hu hs hf he hg hsc hroom hP i hi h₁ h₂ x hx n P₀ f htest
    have hv := hm i hi h₁
    have hL := zero_le_one.trans hs
    have h₃ (z : ℝ) (hz : z ≤ max C D') := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hz hL)
    have hb : Shift.Energy.Budget (p s i) (H s i x) k r d (factor a (max C D') s) := by
      refine ⟨hom s i,hd₀,exp_pos _,?_⟩
      intro t ht₀
      have hl := (hf i hi x hx t ht₀).mono le_rfl le_rfl (h₃ _ (le_max_left ..))
      rw [hv] at hl
      exact hl
    have hcenter := at_point b (hp s i) hv (hfit i hi) (hu i hi h₁ h₂ (hfit i hi) x)
      (ha i hi) (hg i hi x hx) hL hp'
    exact (origin hb (hsc i h₁) hc hC₀.le hroom.1 hroom.2 (by omega) (hU i)
      ((he i hi h₁ h₂ x hx).mono (h₃ _ (le_max_right ..))) hcenter
      (mem_range_succ_iff.mp hj) htest).trans hP
  filter_upwards [(eventually_all_finset (range (k+1))).mpr low]
    with s h i hi h₁ h₂ x hx n P j hj
  exact h j (mem_range_succ_iff.mpr hj) i hi h₁ h₂ x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
