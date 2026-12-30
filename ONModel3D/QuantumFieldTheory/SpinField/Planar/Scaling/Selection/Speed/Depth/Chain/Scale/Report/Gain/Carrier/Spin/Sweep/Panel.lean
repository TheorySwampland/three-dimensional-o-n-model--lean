module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Readings
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed probes on the moving letter laws. Pointwise convergence
of the columns implies uniform convergence over the starting levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset MeasureTheory Reference Contact Signal
open Selection.Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recursion (testRows Moving)
open Real (exp)
open scoped Topology Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype I] {q : Letters A} {κ d D : ℝ} (J : Finset (Probe.Index A))

def panelAt (h : ∀ S x, 0 < entries q S x) (hh : Homogeneous q)
    (L : (I → ℝ) →ₗ[ℝ] Hilbert q) : (I → ℝ) →L[ℝ] ↥J → ℝ :=
  ContinuousLinearMap.pi fun j : J => probeRow h hh L j.val

theorem probe_price (hκ : 0 < κ) (hd : 0 < d) : ∃ C > (0:ℝ),
    ∀ {q : Letters A}, Lower q κ → ∀ (hh : Homogeneous q) (j : J)
      {D : ℝ} {f : ∀ r, Word A r → ℝ}, Decays q 2 d D f → |Probe.read hh j.val f| ≤ C*D := by
  choose C hC hb using fun j : J => Probe.bound hκ hd j.val
  have hc : 0 ≤ ∑ j, C j := sum_nonneg fun j _ => (hC j).le
  refine ⟨1+∑ j, C j,by positivity,?_⟩
  intro q hp hh j D f hf
  refine (hb j hp hh hf).trans (mul_le_mul_of_nonneg_right ?_ hf.nonneg)
  exact (single_le_sum (f := C) (fun i _ => (hC i).le) (mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem panel_bound (hκ : 0 < κ) (hd : 0 < d) : ∃ C > (0:ℝ),
    ∀ {q : Letters A} (h : ∀ S x, 0 < entries q S x) (_ : Lower q κ) (hh : Homogeneous q)
      {D : ℝ} {L : (I → ℝ) →ₗ[ℝ] Hilbert q}, 0 ≤ D →
      (∀ i : I, Decays q 2 d D (canon h (L (Pi.single i 1)))) →
      ∀ x, ‖panelAt J h hh L x‖ ≤ C*D*‖x‖ := by
  obtain ⟨C,hC,hb⟩ := probe_price J hκ hd
  refine ⟨(Fintype.card I+1:ℝ)*C,by positivity,?_⟩
  intro q h hp hh D L hD hf x
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  change ‖probeRow h hh L j.val x‖ ≤ _
  conv_lhs => rw [pi_eq_sum_univ' x,map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (‖x‖ * (C*D)) fun i _ => ?_).trans ?_)
  · rw [map_smul,norm_smul,row_single,Real.norm_eq_abs]
    exact mul_le_mul (norm_le_pi_norm x i) (hb hp hh j (hf i)) (abs_nonneg _) (norm_nonneg _)
  rw [card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ ‖x‖ * (C*D))).trans_eq ?_
  ring

theorem panel_converges {σ : Type*} {F : Filter σ} [F.NeBot] {p : σ → Letters A}
    (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ) (hq : Lower q κ)
    (h : ∀ i S x, 0 < entries (p i) S x) (h₀ : ∀ S x, 0 < entries q S x)
    (hh : ∀ i, Homogeneous (p i)) (hh₀ : Homogeneous q)
    {L : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (p i)} {L₀ : (I → ℝ) →ₗ[ℝ] Hilbert q}
    (hd : 0 < d) (hw : Words F p q)
    (hf : ∀ x, Follows F p q (fun i => L i (Pi.single x 1)) (L₀ (Pi.single x 1)))
    (hb : ∀ x, ∀ᶠ i in F, Decays (p i) 2 d D (canon (h i) (L i (Pi.single x 1)))) :
    Tendsto (fun i => panelAt J (h i) (hh i) (L i)) F (𝓝 (panelAt J h₀ hh₀ L₀)) := by
  refine Recursion.tendsto_of_columns fun x => tendsto_pi_nhds.mpr fun j => ?_
  simp only [panelAt,ContinuousLinearMap.pi_apply,row_single]
  exact Probe.tendsto hκ hq hh₀ hp hh j.val hd hw (hb x) (canon_tendsto h h₀ hw (hf x))

variable {σ : Type*} {F : Filter σ} {K : σ → ℕ} {p : σ → ℕ → Letters A}
    {L : ∀ s, ℕ → ∀ j, (I → ℝ) →ₗ[ℝ] Hilbert (p s j)} {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q}

def probes (h : ∀ s j S x, 0 < entries (p s j) S x) (hh : ∀ s j, Homogeneous (p s j))
    (L : ∀ s, ℕ → ∀ j, (I → ℝ) →ₗ[ℝ] Hilbert (p s j)) (s : σ) (i j : ℕ) :
    (I → ℝ) →ₗ[ℝ] ↥J → ℝ :=
  (panelAt J (h s j) (hh s j) (L s i j)).toLinearMap

theorem panel_moving [F.NeBot] (hκ : 0 < κ) (hd : 0 < d) : ∃ B > (0:ℝ),
    ∀ {c D : ℝ} (h : ∀ s j S x, 0 < entries (p s j) S x) (h₀ : ∀ S x, 0 < entries q S x)
      (hh : ∀ s j, Homogeneous (p s j)) (hh₀ : Homogeneous q),
      0 ≤ D → 0 ≤ c → (∀ s j, Lower (p s j) κ) → Lower q κ → Tendsto K F atTop →
      (∀ l, Words (positions F K) (fun a => p a.1 (a.2+l+1)) q) →
      (∀ l x, Follows (positions F K) (fun a => p a.1 (a.2+l+1)) q
        (fun a => L a.1 a.2 (a.2+l+1) (Pi.single x 1)) (L₀ l (Pi.single x 1))) →
      (∀ᶠ s in F, ∀ j ≤ 3*K s, ∀ i < j, ∀ x, Decays (p s j) 2 d
        (D*exp (-(c*((j:ℝ)-i)))) (canon (h s j) (L s i j (Pi.single x 1)))) →
      let O₀ := fun l => panelAt J h₀ hh₀ (L₀ l)
      Moving F K (fun s => padded (K s) (probes J h hh L s) O₀) O₀ c (B*D) := by
  obtain ⟨B,hB,hb⟩ := panel_bound (I := I) J hκ hd
  refine ⟨B,hB,?_⟩
  intro c D h h₀ hh hh₀ hD hc hp hq hK hw hf hg O₀
  have : (positions F K).NeBot := positions_neBot
  have ht : Approaches F K (probes J h hh L) O₀ := by
    intro l
    have he (a : σ × ℕ) :
        (probes J h hh L a.1 a.2 (a.2+l+1)).toContinuousLinearMap =
          panelAt J (h a.1 (a.2+l+1)) (hh a.1 (a.2+l+1)) (L a.1 a.2 (a.2+l+1)) :=
      ContinuousLinearMap.ext fun _ => rfl
    simp only [he]
    refine panel_converges (I := I) (F := positions F K) (p := fun a => p a.1 (a.2+l+1))
      (L₀ := L₀ l) J hκ (fun a => hp a.1 (a.2+l+1)) hq
      (fun a => h a.1 (a.2+l+1)) h₀ (fun a => hh a.1 (a.2+l+1)) hh₀
      (L := fun a => L a.1 a.2 (a.2+l+1)) (D := D) hd (hw l) (hf l) ?_
    intro x
    refine position_eventually.mpr ?_
    filter_upwards [hg,hK.eventually (eventually_ge_atTop (l+1))] with s hs hks i hi
    refine (hs (i+l+1) (by omega) i (by omega) x).mono le_rfl le_rfl
      (mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)))
    exact mul_nonneg hc (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
  refine ht.moving hK hc (mul_nonneg hB.le hD) ?_
  filter_upwards [hg] with s hs j hj i hi x
  rw [mul_assoc B D]
  exact hb (h s j) (hp s j) (hh s j) (by positivity) (hs j (by omega) i hi) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
end
