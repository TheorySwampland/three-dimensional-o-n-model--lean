module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Order.Compact

/-! The canonical layers follow the vectors. A common exponential budget
gives a limit along every ultrafilter. A root gradient which tends to
zero along the letter laws vanishes for the limit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory Reference
open Feedback (summed layer_total layer_norm)
open Meet.Reading (Hilbert)
open Meet.Restart
open Real (exp)
open Recovery.Letter (Word)
open LocalTest (regular condition)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {p : ι → Letters A} {q : Letters A}
    {V : ∀ i, Hilbert (p i)} {W : Hilbert q} {k : ℕ} {d D : ℝ}
    (h₀ : ∀ i S x, 0 < entries (p i) S x) (h₁ : ∀ S x, 0 < entries q S x)

theorem canon_tendsto (hp : Words l p q) (h : Follows l p q V W) (r : ℕ) (y : Word A r) :
    Tendsto (fun i => canon (h₀ i) (V i) r y) l (𝓝 (canon h₁ W r y)) := by
  have hi : Follows l p q (fun i => inner (h₀ i) (V i) r) (inner h₁ W r) := by
    cases r with
    | zero => exact Follows.zero
    | succ r => exact h.localize hp h₀ h₁ (box r)
  simp only [canon,average_word]
  exact ((hp _ y).inv₀ (h₁ _ y).ne').mul ((follows_word _ y).inner hp (h.sub hi))

theorem canon_limit [l.NeBot] (hp : Words l p q) (h : Follows l p q V W) (hk : 0 < k)
    (hf : ∀ᶠ i in l, Decays (p i) k d D (canon (h₀ i) (V i))) : Decays q k d D (canon h₁ W) :=
  decays_limit hp h₀ h₁ hk hf fun r y => canon_tendsto h₀ h₁ hp h r y

theorem summed_canon {p : Letters A} (hp : ∀ S x, 0 < entries p S x) {V : Hilbert p} (hk : 1 ≤ k)
    (hd : 0 < d) (hf : Decays p (2*k) d D (canon hp V)) : summed p (canon hp V) = V :=
  (canon_hasSum hp V hd (by omega) hf).tsum_eq

theorem norm_budget {p : Letters A} (hp : ∀ S x, 0 < entries p S x) {V : Hilbert p} (hk : 1 ≤ k)
    (hd : 0 < d) (hf : Decays p (2*k) d D (canon hp V)) : ‖V‖ ≤ D := by
  have hs := canon_hasSum hp V hd (by omega) hf
  refine le_of_tendsto hs.norm (.of_forall fun S => ?_)
  exact (norm_sum_le _ _).trans ((sum_le_sum fun r _ => layer_norm hk r).trans (layer_total hd hf S))

include h₁ in
/-- A common budget gives a limit along each ultrafilter. -/
theorem exists_follows {l : Ultrafilter ι} (hp : Words l p q) (hk : 1 ≤ k) (hd : 0 < d)
    (hf : ∀ᶠ i in (l : Filter ι), Decays (p i) (2*k) d D (canon (h₀ i) (V i))) :
    ∃ W : Hilbert q, Follows l p q V W := by
  have hlim (r : ℕ) (y : Word A r) :
      ∃ a : ℝ, Tendsto (fun i => canon (h₀ i) (V i) r y) (l : Filter ι) (𝓝 a) := by
    let c := entries q (box r) y
    have hc : 0 < c := h₁ _ y
    let B := (c/2)⁻¹*(2*D)
    have hb : ∀ᶠ i in (l : Filter ι), canon (h₀ i) (V i) r y ∈ Set.Icc (-B) B := by
      filter_upwards [hf,(hp (box r) y).eventually_const_lt (half_lt_self hc)] with i hi hj
      rw [Set.mem_Icc,← abs_le,canon,average_word,abs_mul,abs_of_pos (inv_pos.mpr (h₀ i _ y))]
      have hn := norm_budget (h₀ i) hk hd hi
      have hw : ‖(Hilbert.tests (p i)).word (box r) y‖ ≤ 1 := by
        have h₂ := expand_pair (p i) (box r) (fun x => if y = x then 1 else 0) fun x => if y = x then 1 else 0
        have he : (Hilbert.tests (p i)).expand (box r) (fun x => if y = x then 1 else 0) =
            (Hilbert.tests (p i)).word (box r) y := by
          simp [Meet.Reading.Tests.expand,ite_smul]
        rw [he,real_inner_self_eq_norm_sq] at h₂
        simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true] at h₂
        have h₃ : entries (p i) (box r) y ≤ 1 := measureReal_le_one
        nlinarith only [h₂,h₃,norm_nonneg ((Hilbert.tests (p i)).word (box r) y)]
      have hin : ‖V i - inner (h₀ i) (V i) r‖ ≤ 2*D := by
        refine (norm_sub_le _ _).trans ?_
        have : ‖inner (h₀ i) (V i) r‖ ≤ ‖V i‖ := by
          cases r with
          | zero => simp only [inner,norm_zero]; exact norm_nonneg _
          | succ r => exact localize_le (h₀ i) (box r) (V i)
        linarith only [hn,this]
      refine mul_le_mul (inv_anti₀ (half_pos hc) hj.le) ((abs_real_inner_le_norm _ _).trans ?_)
        (abs_nonneg _) (inv_nonneg.mpr (half_pos hc).le)
      exact (mul_le_mul hw hin (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds
      (l.map fun i => canon (h₀ i) (V i) r y) (le_principal_iff.mpr hb)
    exact ⟨a,ha⟩
  choose g hg using hlim
  refine ⟨summed q g,(follows_layers hp h₀ h₁ hk hd hf hg).congr ?_⟩
  filter_upwards [hf] with i hi
  exact summed_canon (h₀ i) hk hd hi

private theorem follows_touch (hh : ∀ i, Homogeneous (p i)) (hq : Homogeneous q)
    {f : ι → ∀ r, Word A r → ℝ} {g : ∀ r, Word A r → ℝ}
    (hg : ∀ r y, Tendsto (fun i => f i r y) l (𝓝 (g r y))) (r : ℕ) :
    Follows l p q (fun i => touch (hh i) (f i) 0 r) (touch hq g 0 r) :=
  Follows.sum _ fun u _ => (follows_expand (hg r)).translate hh hq u

/-- A vanishing gradient of the laws gives a zero gradient of the limit. -/
theorem gradient_limit [l.NeBot] {κ : ℝ} (hκ : 0 < κ) (hl : ∀ i, Lower (p i) κ)
    (hh : ∀ i, Homogeneous (p i)) (hq : Homogeneous q) (hp : Words l p q) (h : Follows l p q V W)
    (hd : 0 < d) (hD : 0 < D) (hf : ∀ᶠ i in l, Decays (p i) 2 d D (canon (h₀ i) (V i)))
    (hz : Tendsto (fun i => ‖Carrier.gradient (hh i) (canon (h₀ i) (V i)) 0‖) l (𝓝 0)) :
    Carrier.gradient hq (canon h₁ W) 0 = 0 := by
  have hW := canon_limit h₀ h₁ hp h (by norm_num) hf
  have hm : (0:Site) ∈ box 0 := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr
    fun j => by simp
  let Φ (i : ι) := ∑' r, touch (hh i) (canon (h₀ i) (V i)) 0 r
  let Ψ := ∑' r, touch hq (canon h₁ W) 0 r
  obtain ⟨C,hC,hr⟩ := layer_budget hd
  have hg := fun r y => canon_tendsto h₀ h₁ hp h r y
  have hΦ : Follows l p q Φ Ψ := by
    refine Follows.of_close fun ε hε => ?_
    have ht : Tendsto (fun n : ℕ => C*D*exp (-(d/32*(n:ℝ)))) atTop (𝓝 0) := by
      have h₂ : Tendsto (fun n : ℕ => d/32*(n:ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
      simpa only [mul_zero,Function.comp_def] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₂).const_mul (C*D)
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
    have hb {r : Letters A} (hu : Homogeneous r) {a : ∀ r, Word A r → ℝ} (ha : Decays r 2 d D a) :
        ‖(∑' j, touch hu a 0 j) - ∑ j ∈ range (n/16+1), touch hu a 0 j‖ ≤ ε := by
      have hs := touch_summable hu hd le_rfl ha 0
      have he : (∑' j, touch hu a 0 j) - ∑ j ∈ range (n/16+1), touch hu a 0 j = reserve hu a 0 n :=
        (eq_sub_of_add_eq' (hs.sum_add_tsum_nat_add (n/16+1))).symm
      obtain ⟨_,h₂,h₃⟩ := hr hu le_rfl hD ha (Nat.zero_le n)
      rw [he]
      exact (Meet.Reading.Orbit.Moment.two_le le_rfl h₂).trans (h₃.trans hn.le)
    refine ⟨fun i => ∑ j ∈ range (n/16+1), touch (hh i) (canon (h₀ i) (V i)) 0 j,
      ∑ j ∈ range (n/16+1), touch hq (canon h₁ W) 0 j,
      Follows.sum _ fun r _ => follows_touch hh hq hg r,?_,hb hq hW⟩
    filter_upwards [hf] with i hi
    exact hb (hh i) hi
  have hv : Tendsto (fun i => ‖Φ i - condition (p i) 0 (Φ i)‖) l (𝓝 0) := by
    refine hz.congr' ?_
    filter_upwards [hf] with i hi
    rw [← touch_gradient (hh i) hd le_rfl hi hm]
    rfl
  have hx := hΦ.fixed hκ hl hp h₁ hv
  rw [← touch_gradient hq hd le_rfl hW hm]
  exact sub_eq_zero.mpr hx.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
