module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Recovery

/-! Compare both axes at arbitrary moving centers, keeping the
radius parameter and the detector change separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Filter Real Reference
open Residue.Sheet (Point)
open Meet (PositiveScale window)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {m k a : ℕ} {L κ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {u : Letters A} {p q : ℕ → ℤ → Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Detector A X}

abbrev Test (w : ℕ → ℝ) (L : ℝ) := Point (fun n => L * window w n) × ℝ

def sample (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (L : ℝ) : Filter (Test w L) :=
  (sites l w L ×ˢ 𝓝 (0:ℝ)) ⊓ principal {s | w s.1.1 ^ (2*m) ≤ s.2}

theorem first (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (L : ℝ) :
    Tendsto Prod.fst (sample l w m L) (sites l w L) :=
  tendsto_fst.mono_left inf_le_left

theorem radius (hw : PositiveScale l w) (m : ℕ) (L : ℝ) :
    PositiveScale (sample l w m L) Prod.snd := by
  refine ⟨?_,tendsto_snd.mono_left inf_le_left⟩
  have ht : Tendsto (fun s => s.1.1) (sample l w m L) l :=
    tendsto_comap.comp (first l w m L)
  have hb : ∀ᶠ s in sample l w m L, w s.1.1 ^ (2*m) ≤ s.2 :=
    eventually_inf_principal.mpr (.of_forall fun _ h => h)
  exact ((ht.eventually hw.pos).and hb).mono fun _ h => (pow_pos h.1 _).trans_le h.2

theorem uniform {P : Test w L → Prop} (h : ∀ᶠ s in sample l w m L, P s) :
    ∃ δ > (0:ℝ), ∀ᶠ n in l, ∀ i : ℤ, ∀ hi : (i.natAbs:ℝ) ≤ L * window w n,
      ∀ H, w n ^ (2*m) ≤ H → H ≤ δ → P (⟨n,i,hi⟩, H) := by
  obtain ⟨_,ha,t,ht,hp⟩ := eventually_prod_iff.mp (eventually_inf_principal.mp h)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (show {x | t x} ∈ 𝓝 (0:ℝ) from ht)
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [eventually_comap.mp ha] with n hn i hi H hH hu
  have hz : 0 ≤ w n ^ (2*m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hp' : 0 ≤ H := hz.trans hH
  refine hp (hn ⟨n,i,hi⟩ rfl) (he ?_) hH
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hp']
  exact hu.trans_lt (half_lt_self hε)

def signal (D : Detector A X) (p q : ℕ → ℤ → Letters A) (s : Test w L) :=
  gap D p q s.1.1 s.1.2.val

def price (D : Detector A X) (p q : ℕ → ℤ → Letters A) (s : Test w L) :=
  ‖signal D p q s‖ + s.2 ^ 2

theorem price_scale (hp : Track l w K u p κ) (hq : Track l w K u q κ)
    (hw : PositiveScale l w) (D : Detector A X) (m : ℕ) (L : ℝ) :
    PositiveScale (sample l w m L) (price D p q) := by
  have hs := radius hw m L
  refine ⟨hs.pos.mono fun _ hx => add_pos_of_nonneg_of_pos (norm_nonneg _) (pow_pos hx _),?_⟩
  have hr (z : ℕ → ℤ → Letters A) (hz : Track l w K u z κ) :
      Tendsto (fun s => D.read (z s.1.1 s.1.2.val)) (sample l w m L) (𝓝 (D.read u)) := by
    have ht : Tendsto (fun i => entries (z i.1 i.2.val)) (sites l w L) (𝓝 (entries u)) :=
      tendsto_pi_nhds.mpr fun B => tendsto_pi_nhds.mpr (hz.limit L B)
    exact (D.continuous_eval.tendsto _).comp (ht.comp (first l w m L))
  have hh := ((hr p hp).sub (hr q hq)).norm.add (hs.zero.pow 2)
  rw [sub_self,norm_zero,zero_add,zero_pow two_ne_zero] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
