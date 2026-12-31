module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Sequence
import Mathlib.Tactic.Positivity

/-! The sum on each fixed coordinate varies continuously in the
finite-word topology. The common moment bound also permits the
coordinate to vary while the underlying law changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Carrier.Contact (Words Follows)

variable {ι : Type} {l : Filter ι} {q : ι → Letters A} {y : ∀ i, Base β K (q i)}
    {f : Frame x F} {g : ∀ i, Frame (y i) F}
    {u : f.Lift k α P} {v : ∀ i, (g i).Lift k α P}

section

omit [Nonempty A] in
theorem reindex {T : Type} {u : Filter T} {a : T → ι} {X : ∀ i, Hilbert (q i)}
    (ha : Tendsto a u l) (h : Follows l q p X V) :
    Follows u (q ∘ a) p (fun i => X (a i)) V := by
  intro ε hε
  obtain ⟨S,Y,W,hY,hX,hV⟩ := h ε hε
  exact ⟨S,Y ∘ a,W,fun w => (hY w).comp ha,ha.eventually hX,hV⟩

theorem limit_follows (hk : 2 ≤ k) (hα : 0 < α)
    (h : ∀ n, Follows l q p (fun i => (g i).column z n) (f.column z n)) :
    Follows l q p (fun i => (v i).linear z) (u.linear z) := by
  refine Follows.of_close fun ε hε => ?_
  obtain ⟨n,hn⟩ := ((Spectrum.exp_small hα (P*‖z‖)).eventually_lt_const hε).exists
  refine ⟨_,_,h n,.of_forall fun i => ?_,?_⟩
  · have ht := ((v i).tail z n).whole
    exact (Meet.Reading.Orbit.Moment.two_le hk ht.1).trans (ht.2.trans hn.le)
  · have ht := (u.tail z n).whole
    exact (Meet.Reading.Orbit.Moment.two_le hk ht.1).trans (ht.2.trans hn.le)

theorem varying {T : Type} {L : Filter T} {b : T → ι} {w : T → F}
    (hk : 2 ≤ k) (hb : Tendsto b L l) (hw : Tendsto w L (𝓝 z))
    (h : Follows l q p (fun i => (v i).linear z) (u.linear z)) :
    Follows L (q ∘ b) p (fun i => (v (b i)).linear (w i)) (u.linear z) := by
  refine Follows.of_close fun ε hε => ⟨_,_,reindex hb h,?_,by simpa using hε.le⟩
  have ht : Tendsto (fun i => P*‖w i-z‖) L (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using (hw.sub_const z).norm.const_mul P
  filter_upwards [ht.eventually_lt_const hε] with i hi
  rw [← map_sub]
  exact ((v (b i)).norm hk (w i-z)).trans hi.le

theorem unit_nonzero (hp : Words l q p) (hk : 2 ≤ k)
    (h : ∀ z, Follows l q p (fun i => (v i).linear z) (u.linear z))
    (hz : ∀ z, ‖z‖ = 1 → u.linear z ≠ 0) [FiniteDimensional ℝ F] :
    ∃ δ > (0:ℝ), ∀ᶠ i in l, ∀ z, ‖z‖ = 1 → δ ≤ ‖(v i).linear z‖ := by
  apply away (l := l) (fun i z => ‖(v i).linear z‖) (fun _ _ => norm_nonneg _)
  intro T L _ b w z he hb hw ht
  have hh : Words L (q ∘ b) p := fun S y => (hp S y).comp hb
  have hi := varying hk hb hw (h z)
  exact hz z he (norm_eq_zero.mp (tendsto_nhds_unique (hi.norm hh) ht))

end

/-! A root gradient that becomes arbitrarily small on the coordinate
sphere vanishes in the limit by the uniform tail bound. It is enough
to prove injectivity for the one physical model at that limit. -/

section

variable {κ : ℝ}

theorem Frame.Lift.root_smul (u : f.Lift k α P) (hk : 2 ≤ k) (hα : 0 < α)
    (a : ℝ) (z : F) :
    ‖x.root (u.linear (a • z))‖ = |a| * ‖x.root (u.linear z)‖ := by
  have hv := (slim_lower (u.smooth z) (by omega) hk).decays (by decide) hα
  have hw := (slim_lower (u.smooth (a • z)) (by omega) hk).decays (by decide) hα
  rw [map_smul] at hw ⊢
  rw [Base.root,Contact.gradient_smul x.strict x.homogeneous a (half_pos hα) (half_pos hα)
    hv hw,norm_smul,Real.norm_eq_abs]
  rfl

theorem root_nonzero [FiniteDimensional ℝ F] (hp : Words l q p) (hk : 2 ≤ k)
    (hα : 0 < α) (hP : 0 < P) (hκ : 0 < κ) (hl : ∀ i, Lower (q i) κ)
    (h : ∀ z, Follows l q p (fun i => (v i).linear z) (u.linear z))
    (hz : ∀ z, ‖z‖ = 1 → x.root (u.linear z) ≠ 0) :
    ∃ δ > (0:ℝ), ∀ᶠ i in l, ∀ z, ‖z‖ = 1 → δ ≤ ‖(y i).root ((v i).linear z)‖ := by
  apply away (l := l) (fun i z => ‖(y i).root ((v i).linear z)‖) (fun _ _ => norm_nonneg _)
  intro T L _ b w z he hb hw ht
  have hh : Words L (q ∘ b) p := fun S y => (hp S y).comp hb
  have hi := varying hk hb hw (h z)
  have hn : ∀ᶠ i in L, ‖w i‖ < 2 := hw.norm.eventually_lt_const (he.trans_lt one_lt_two)
  have hr := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hα)))
  refine hz z he (Contact.gradient_limit (fun i => (y (b i)).strict) x.strict hκ
    (fun i => hl (b i)) (fun i => (y (b i)).homogeneous) x.homogeneous hh hi
    (half_pos hα) (by positivity : 0 < P*2*exp α*(1-exp (-(α/2)))⁻¹) ?_ ht)
  filter_upwards [hn] with i hwi
  have hs := slim_lower ((v (b i)).smooth (w i)) (by omega) hk
  exact (hs.mono le_rfl (mul_le_mul_of_nonneg_left hwi.le hP.le)).decays (by decide) hα

theorem visible [FiniteDimensional ℝ F] (hp : Words l q p) (hk : 2 ≤ k)
    (hα : 0 < α) (hP : 0 < P) (hκ : 0 < κ) (hl : ∀ i, Lower (q i) κ)
    (hc : ∀ z n, Follows l q p (fun i => (g i).column z n) (f.column z n))
    (hz : ∀ z, ‖z‖ = 1 → x.root (u.linear z) ≠ 0) (v : ∀ i, (g i).Lift k α P) :
    ∃ H > (0:ℝ), ∀ᶠ i in l, (v i).Visible H := by
  have h (z : F) := limit_follows (u := u) (v := v) hk hα (hc z)
  have h₀ (z : F) (he : ‖z‖ = 1) : u.linear z ≠ 0 := by
    intro hz'
    have ht := u.root_smul hk hα 0 z
    rw [zero_smul,map_zero,abs_zero,zero_mul] at ht
    exact hz z he (by rw [hz']; exact norm_eq_zero.mp ht)
  obtain ⟨δ,hδ,hd⟩ := unit_nonzero hp hk h h₀
  obtain ⟨ε,hε,hs⟩ := root_nonzero hp hk hα hP hκ hl h hz
  refine ⟨max δ⁻¹ ε⁻¹,(inv_pos.mpr hδ).trans_le (le_max_left _ _),?_⟩
  filter_upwards [hd,hs] with i hi hj z
  constructor
  · have h₁ := extend_unit (fun z => ‖(v i).linear z‖) (fun _ => norm_nonneg _)
      (fun a w => by rw [map_smul,norm_smul,Real.norm_eq_abs]) hδ hi z
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have h₂ := extend_unit (fun z => ‖(y i).root ((v i).linear z)‖) (fun _ => norm_nonneg _)
      ((v i).root_smul hk hα) hε hj z
    exact h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
