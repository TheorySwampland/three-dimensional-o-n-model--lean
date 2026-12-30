module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Several updates in a row are one update with a longer rule. The
longer rule keeps the free margin of its last step, so every local
letter function becomes an input of the spin chain after finitely many
levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed Meet
open Meet.Reading (Hilbert)
open Recovery.Layer.Band.Tree (one combine child extent power merge push group iterate_read
  combine_assoc)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {B : Type} [Fintype B] {m M s : ℕ}

theorem central_merge {T₀ : Site → Word B M → Law B} {T : Site → Word B m → Law B} (hs : s ≤ m)
    (hT : Central m s T) : Central (combine m M) (width M*s) (merge T₀ T) := by
  intro i w v hw
  let c (x : ↥(box (m-s))) : ↥(box m) := ⟨x.val,Cut.box_subset (Nat.sub_le _ _) x.property⟩
  have hc : Function.Injective c := fun x y h =>
    Subtype.ext (congrArg (fun z : ↥(box m) => z.val) h)
  let b₀ : B := Classical.choice (T₀ 0 (group B m M w ⟨0,Construction.WallGate.origin_mem m⟩)).nonempty
  let fill (y : ↥(box (m-s)) → B) (x : ↥(box m)) : B :=
    if h : x.val ∈ box (m-s) then y ⟨x.val,h⟩ else b₀
  have hval (z : Word B (combine m M)) (a : B) : (merge T₀ T i z).mass a =
      ∑ y : ↥(box (m-s)) → B, (∏ j, (T₀ (child m i (c j)) (group B m M z (c j))).mass (y j))*
        (T i (fill y)).mass a := by
    change (((Law.array fun d => T₀ (child m i d) (group B m M z d)).bind (T i)).mass a) = _
    rw [Law.bind_mass]
    refine Eq.trans (sum_congr rfl fun x _ => ?_)
      (marginal_sum hc (fun d => T₀ (child m i d) (group B m M z d)) fun y => (T i (fill y)).mass a)
    refine congrArg (_*·) (congrArg (fun L : Law B => L.mass a) (hT i x _ fun e he => ?_))
    change x e = if h : e.val ∈ box (m-s) then (x ∘ c) ⟨e.val,h⟩ else b₀
    rw [dite_eq_left he]
    rfl
  have hg (j : ↥(box (m-s))) : group B m M w (c j) = group B m M v (c j) := by
    funext e
    refine hw _ ?_
    change child M j.val e ∈ box (combine m M-width M*s)
    refine mem_box_norm.mpr ?_
    have h₁ : ‖width M • j.val‖ ≤ width M*((m:ℝ)-s) := by
      have h := mem_box_norm.mp j.property
      rw [Nat.cast_sub hs] at h
      refine (pi_norm_le_iff_of_nonneg (by
        have : (s:ℝ) ≤ m := Nat.cast_le.mpr hs
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this))).mpr fun k => ?_
      rw [Pi.smul_apply,nsmul_eq_mul,norm_mul,Int.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm j.val k).trans h) (Nat.cast_nonneg _)
    have h₂ : width M*s ≤ combine m M := by
      unfold combine
      rw [Nat.mul_comm m]
      exact (Nat.mul_le_mul_left _ hs).trans (Nat.le_add_right _ _)
    rw [Nat.cast_sub h₂]
    refine (norm_add_le _ _).trans ((add_le_add h₁ (mem_box_norm.mp e.property)).trans_eq ?_)
    unfold combine
    push_cast
    ring
  ext a
  rw [hval,hval]
  simp only [hg]

/-- The half side of the blocks which enter the last step. -/
def core (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => extent m k

theorem power_central {T : Site → Word B m → Law B} (hs : s ≤ m) (hT : Central m s T) (k : ℕ) :
    Central (extent m k) (width (core m k)*s) (power T k) := by
  cases k with
  | zero =>
    have h : width (core m 0)*s = s := by simp [core,width]
    rw [h]
    exact hT
  | succ k => exact central_merge hs hT

theorem core_extent (m k : ℕ) : extent m k = combine m (core m k) := by
  cases k with
  | zero => simp [core,extent,combine,width]
  | succ k => rfl

theorem margin_extent (hs : s ≤ m) (k : ℕ) : width (core m k)*s ≤ extent m k := by
  rw [core_extent]
  unfold combine
  rw [Nat.mul_comm m]
  exact (Nat.mul_le_mul_left _ hs).trans (Nat.le_add_right _ _)

variable {ℓ : ℕ → ℕ} {n : ℕ}

theorem family_radius (hℓ : ∀ i, ℓ (i+1) = combine m (ℓ i)) (k : ℕ) :
    ℓ (k+1) = combine (extent m k) (ℓ 0) := by
  induction k with
  | zero => exact hℓ 0
  | succ k ih => rw [hℓ,ih,extent,combine_assoc]

theorem family_read {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {T : Site → Word B m → Law B}
    (hP : ∀ i < n, ∀ σ, (P (i+1)).read σ = (one (P i) m T).output.read σ) {k : ℕ} (hk : k < n)
    (σ : Ω) : (P (k+1)).read σ = (one (P 0) (extent m k) (power T k)).output.read σ := by
  have h (j : ℕ) (hj : j ≤ n) : (P j).read σ = (push T)^[j] ((P 0).read σ) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',← ih (by omega)]
      exact hP j (by omega) σ
  exact (h (k+1) hk).trans (iterate_read T (P 0) σ k).symm

variable [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {ν : ProbabilityMeasure Ω}
    {κ δ : ℝ}

/-- After `k+1` levels a letter function of a small box is an input of
the spin chain. -/
theorem tower_reads {K : Channel (width m) B} (hc : Mixing.Interior K) (hs₀ : 1 ≤ s) (hs : s ≤ m)
    (hT : Central m s (Terminal.rule hc)) (hℓ : ∀ i, ℓ (i+1) = combine m (ℓ i))
    {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    (hP : ∀ i < n, ∀ σ, (P (i+1)).read σ = (one (P i) m (Terminal.rule hc)).output.read σ)
    {q : ℕ → Letters B} (hr : ∀ i, Reported ν (q i) (P i) κ δ) (hh : ∀ i, Homogeneous (q i))
    {k r : ℕ} (hk : k < n) (hq : ∀ i < k+1, K.push (q i) = q (i+1)) (hrk : r ≤ core m k)
    {F : (Site → B) → ℝ} (hF : DependsOn F (box r : Set Site)) {G : Hilbert (q 0)}
    (hG : ⇑G =ᵐ[(q 0).toMeasure] F) :
    Reads (reader (P (k+1))) ν (advanceTower hh (fun i => (hr i).entries_pos) G (k+1) hq)
      (startValue (reader (P 0)) (extent m k) F)
      (startChange (reader (P 0)) (power (Terminal.rule hc) k) F) := by
  have hcomp := (Spatial.compose hc (fun i => (hr i).entries_pos)
    (blockSum (hh 0) (extent m k) G) hq).2
  rw [← advanceTower_eq hh (fun i => (hr i).entries_pos) G k hq] at hcomp
  have hsum : ⇑(blockSum (hh 0) (extent m k) G) =ᵐ[(q 0).toMeasure] summedBlock (extent m k) F := by
    rw [blockSum_apply]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h₁ : ∀ᵐ w ∂(q 0).toMeasure, ∀ d : ↥(box (extent m k)),
        (Meet.Restart.Layer.translate (hh 0) d.val G) w = F (Reference.shift d.val w) :=
      ae_all_iff.mpr fun d => (Meet.Restart.Layer.translate_ae (hh 0) d.val G).trans
        ((Meet.Restart.Layer.shift_preserves (hh 0) d.val).quasiMeasurePreserving.ae_eq_comp hG)
    filter_upwards [h₁] with w hw
    rw [Finset.sum_apply]
    unfold summedBlock
    rw [← sum_coe_sort (box (extent m k))]
    exact sum_congr rfl fun d _ => hw d
  have hrad := family_radius hℓ k
  have hread := fun σ => family_read hP hk σ
  have hmargin : 2*r ≤ width (core m k)*s := by
    have h₁ : 2*core m k ≤ width (core m k) := by unfold width; omega
    exact (Nat.mul_le_mul_left 2 hrk).trans (h₁.trans (Nat.le_mul_of_pos_right _ hs₀))
  have hgen : ∀ {ℓ' : ℕ} (_ : ℓ' = combine (extent m k) (ℓ 0)) {P' : Recovery.Letter.Sensor B 0 ℓ'},
      Reported ν (q (k+1)) P' κ δ →
      (∀ σ i a, (P'.read σ i).mass a =
        ((one (P 0) (extent m k) (power (Terminal.rule hc) k)).output.read σ i).mass a) →
      Reads (reader P') ν (advanceTower hh (fun i => (hr i).entries_pos) G (k+1) hq)
        (startValue (reader (P 0)) (extent m k) F)
        (startChange (reader (P 0)) (power (Terminal.rule hc) k) F) := by
    rintro _ rfl P' h' hP'
    exact start_reads (hr 0) h' hmargin (margin_extent hs k) (power_central hs hT k) hP' hF hsum hcomp
  exact hgen hrad (hr (k+1)) fun σ i a => by rw [hread σ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
