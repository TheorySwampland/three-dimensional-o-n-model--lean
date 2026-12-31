module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Visible
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Advance
import Mathlib.Tactic.Positivity

/-! For a fixed power, first keep its inverse coordinate fixed during
each prediction, then use the common spatial tail to pass from word
tests to convergence in the moving Hilbert spaces. -/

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

open Meet.Reading.Orbit.Moment (two_le)

section

omit [Nonempty A] in
theorem power_tendsto (hi : ∀ i, (g i).Inverse d C)
    (hd : ∀ z, Tendsto (fun i => (g i).shift.symm z) l (𝓝 (f.shift.symm z)))
    (z : F) (n : ℕ) :
    Tendsto (fun i => ((g i).shift.symm^n) z) l (𝓝 ((f.shift.symm^n) z)) := by
  induction n with
  | zero => simp only [pow_zero,one_apply_eq_self]; exact tendsto_const_nhds
  | succ n ih =>
    simp only [pow_succ',mul_apply_eq_comp]
    let v := (f.shift.symm^n) z
    let w (i : ι) := ((g i).shift.symm^n) z
    have hs : Tendsto (fun i => C*exp (d/2*1)*‖w i-v‖) l (𝓝 0) := by
      simpa only [w,v,sub_self,norm_zero,mul_zero] using
        (ih.sub_const v).norm.const_mul (C*exp (d/2*1))
    have ht : Tendsto (fun i => (g i).shift.symm (w i-v)) l (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) hs
      simpa only [pow_one,Nat.cast_one] using! hi i 1 (w i-v)
    simpa only [map_sub,sub_add_cancel,zero_add,v,w] using ht.add (hd v)

theorem seed_follows (hk : 2 ≤ k) (hs : ∀ i, (g i).Crude k c C e)
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z))
    {w : ι → F} (hw : Tendsto w l (𝓝 z)) :
    Follows l q p (fun i => (g i).seed (w i)) (f.seed z) := by
  refine Follows.of_close fun ε hε => ⟨_,_,ha z,?_,by simpa using hε.le⟩
  have ht : Tendsto (fun i => C*‖w i-z‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using (hw.sub_const z).norm.const_mul C
  filter_upwards [ht.eventually_lt_const hε] with i hi
  rw [← map_sub]
  have hu := (hs i 0 (w i-z)).whole
  simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,pow_zero,one_apply_eq_self] at hu
  exact (two_le hk hu.1).trans (hu.2.trans hi.le)


theorem column_follows [l.NeBot] (hp : Words l q p) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C)
    (h' : ∀ i, (g i).Estimate k a c C d e)
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z))
    (hd : ∀ z, Tendsto (fun i => (g i).shift.symm z) l (𝓝 (f.shift.symm z))) (z : F) (n : ℕ) :
    Follows l q p (fun i => (g i).column z n) (f.column z n) := by
  let w i := ((g i).shift.symm^n) z
  let w₀ := (f.shift.symm^n) z
  have hs : Follows l q p (fun i => (g i).seed (w i)) (f.seed w₀) :=
    seed_follows hk (fun i => (h' i).crude) ha (power_tendsto (fun i => (h' i).inverse) hd z n)
  suffices ∀ r : ℕ, Follows l q p
      (fun i => ((y i).step^r) ((g i).seed (w i))) ((x.step^r) (f.seed w₀)) from this n
  intro r
  induction r with
  | zero => simpa using hs
  | succ r ih =>
    simp only [pow_succ',mul_apply_eq_comp]
    let B := C*exp (e*((r+1:ℕ):ℝ))*(C*exp (d/2*n)*‖z‖)
    have ht (i : ι) := ((h' i).crude (r+1) (w i)).mono le_rfl
      (mul_le_mul_of_nonneg_left ((h' i).inverse n z)
        (by positivity : 0 ≤ C*exp (e*((r+1:ℕ):ℝ))))
    refine Carrier.Spin.Signal.follows_step hp hp (fun i => (y i).strict)
      (fun i => (y i).strict) x.strict (fun i => (y i).homogeneous) x.homogeneous x.fixed
      (k := 1) le_rfl (half_pos hc) (D := B*exp c*(1-exp (-(c/2)))⁻¹)
      (.of_forall fun i => ?_) (.of_forall fun i => ⟨(y i).fixed,rfl⟩) ih
    have hu := (slim_lower (ht i) (by omega) hk).decays (by decide) hc
    rw [pow_succ',mul_apply_eq_comp] at hu
    exact hu

end

/-! One finite coordinate system gives uniform damping and root
visibility after shrinking the real parameter domain. Shrinking is
allowed separately at each prescribed order. -/

section

variable {κ : ℝ}

/-- A test of injectivity at the physical base, on the limit of the
whole column. The condition only concerns unit coordinates. -/
def Frame.Detected (f : Frame x F) : Prop :=
  ∀ z, ‖z‖ = 1 → ∀ W, Tendsto (f.column z) atTop (𝓝 W) → x.root W ≠ 0

theorem uniform [FiniteDimensional ℝ F] (hp : Words l q p) (hk : 2 ≤ k)
    (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) (he : 0 ≤ e)
    (hκ : 0 < κ) (hl : ∀ i, Lower (q i) κ)
    (h : f.Estimate k a c C d e) (h' : ∀ i, (g i).Estimate k a c C d e)
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z))
    (hs : ∀ z, Tendsto (fun i => (g i).shift.symm z) l (𝓝 (f.shift.symm z)))
    (hz : f.Detected) :
    ∃ r > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ i in l, Nonempty (Band (y i) k a r R) := by
  by_cases hb : l = ⊥
  · subst l
    exact ⟨c,hc,C,hC,by simp⟩
  have : l.NeBot := ⟨hb⟩
  obtain ⟨α,hα,h₁,h₂,h₃⟩ := Spectrum.separates (half_pos hd) hc (add_nonneg he (half_pos hd).le)
  have hP := budget_pos d e hα hC
  obtain ⟨u⟩ := Frame.lift h.crude h.inverse h.defect hk hC.le hα h₁ h₂ h₃
  let v (i : ι) := Classical.choice (Frame.lift (h' i).crude (h' i).inverse (h' i).defect
    hk hC.le hα h₁ h₂ h₃)
  obtain ⟨H,_,ht⟩ := visible (u := u) hp hk hα hP hκ hl
    (column_follows hp hk hc hC.le h' ha hs)
    (fun z hn => hz z hn _ (u.converges z)) v
  refine ⟨min α d,lt_min hα hd,max (budget α d C e*H) (loss d C),
    (loss_pos hd hC).trans_le (le_max_right _ _),?_⟩
  exact ht.mono fun i hi => ⟨(v i).band (h' i) hk hd hC.le hP.le hi⟩

theorem restrict {S : Set ι} (hS : S ∈ l) (y : ∀ i : S, Base β K (q i))
    (h : ∃ r > (0:ℝ), ∃ R > (0:ℝ),
      ∀ᶠ i in comap (Subtype.val : S → ι) l, Nonempty (Band (y i) k a r R)) :
    ∃ r > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ i in l, ∀ v : Base β K (q i), Nonempty (Band v k a r R) := by
  obtain ⟨r,hr,R,hR,hh⟩ := h
  refine ⟨r,hr,R,hR,?_⟩
  filter_upwards [hS,eventually_comap.mp hh] with i hi hj v
  exact hj ⟨i,hi⟩ rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
