module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Time.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Temporal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Recurs
import Mathlib.Tactic.Positivity

/-! Control the physical reverse recursion on a segment starting at the center or one step later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Time

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Marginal.Series (scale scale_pos discount_power)
open Meet.Green (discount discount_one)
open scoped Classical

open Filter Finset MeasureTheory NonGaussian Reference
open WordJet WordJet.Refine WordJet.Shield
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Reading (positive)
open Meet.Taylor (table)
open Jet (Fields Laws Solvers layers)
open Word.Arm (Sampling)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)

include b

theorem shift (hν : IsFreeBoundaryState betaChi ν)
    (he : ε ≤ (Decay.actual hν).choose)
    (hw : Interior.Windows l ν hc q κ ε (Decay.actual hν).choose_spec.2.choose R)
    (ho : (0:Site) ∉ K.cell) (hm : 0 < m) :
    ∀ k r : ℕ, 2 ≤ r → ∃ J a : ℕ, 2 ≤ J ∧ ∃ c > (0:ℝ),
      ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
        ∀ {t M z : ℕ}, z ≤ 1 → z+t ≤ R s → t ≤ M → 4 ≤ M →
        ∀ (G : ℕ → Word A M → Direction) (H : ℝ), 0 < H →
        BoundedJet (table (q s (R s+z)) (positive (hq s (R s+z)) hκ) (box M)) k J H (G 0) →
        Spatial.Evolves hc hκ hq Y F s x (R s+z) t G → ∀ i ≤ t,
          let μ := table (q s (R s+z+i)) (positive (hq s (R s+z+i)) hκ) (box M)
          BoundedJet μ k r (C*(1+M)^a*H*exp (γ*t)) (G i) ∧
          BoundedJet μ k r (C*(1+M)^a*H*exp (γ*t-c*i))
            (fun v => G i v - average univ μ.mass (G i)) := by
  intro k r hr
  obtain ⟨C,hC,c,hc',a,J,hJ,h⟩ := (Decay.actual hν).choose_spec.2.choose_spec k r hr
  obtain ⟨d,hd⟩ := Marginal.Series.weight b k J hJ
  refine ⟨max 2 J,a+d*a,le_max_left ..,c,hc',fun γ hγ => ?_⟩
  obtain ⟨V,_,hv⟩ := hd (scale γ a) (scale_pos hγ a)
  have hV : 1 ≤ max 1 V := le_max_left ..
  refine ⟨C*factor (max 1 V) d m ^ a*exp γ,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (room hV d m)))
    (Real.one_le_exp_iff.mpr hγ.le),?_⟩
  filter_upwards [hv,hw] with s hs ht x hx t M z hz hR hM h₄ G H hH h₀ hg i hi
  have hv := temporal (t := t) hκ (fun j => hq s (R s+z+j)) (H := fun j n =>
    layers hκ (hq s) (Y s x) n (R s+z+j)) h ho hm he (fun j hj =>
      (ht (R s+z+j) (t-j) (by omega)).initial)
    (fun j hj => ((ht (R s+z) t (by omega)).step j hj).1) hM h₄
    (one hV hγ a d m M (t+1)) hH.le (fun j hj =>
      (hs x hx (R s+z+j) (by omega) (combine M m)).1.mono (shifted_bound V hγ a d m M (R s) hz hj.le))
    (G := G) (Decay.lower h₀ le_rfl hJ (le_max_right ..)) hg i hi
  have hp := shifted_price hV hC hγ hH a d m M t
  refine ⟨hv.1.mono hp,hv.2.mono ?_⟩
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc _ (exp (γ*t))]
  exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Time
end
