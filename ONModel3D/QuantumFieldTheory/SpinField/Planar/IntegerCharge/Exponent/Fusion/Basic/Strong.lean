module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Shrink
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Separation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Mixed

/-! Recover the two cross terms in the squared reflection distance by
holding one displacement fixed in the joint limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Filter QFTInfra.Foundation
open scoped Topology

variable {A : Spin} {α : ℝ} {K : Kernel}

private theorem iterated {ι : Type*} {L : Filter ι} [L.NeBot]
    {F : ι → ι → ℂ} {g : ι → ℂ} {c : ℂ}
    (hF : Tendsto (fun p : ι × ι => F p.1 p.2) (L ×ˢ L) (𝓝 c))
    (hg : ∀ᶠ i in L, Tendsto (F i) L (𝓝 (g i))) : Tendsto g L (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hg, (Metric.tendsto_nhds.mp hF _ (half_pos hε)).curry] with i hi he
  exact (le_of_tendsto (hi.dist tendsto_const_nhds)
    (he.mono fun _ h => h.le)).trans_lt (half_lt_self hε)

private theorem fixed_split (hl : PairLimit A α K) {w : Word} (hw : w.Positive)
    {h : Config 2 w.m} (hv : (w.split h).Positive) :
    mixed A α w w h h = (weight α h : ℂ) ^ 2 * gram K (w.split h) (w.split h) ∧
    Tendsto (fun k => mixed A α w w h k + mixed A α w w k h) (shrinking w.m)
      (𝓝 ((weight α h : ℂ) * (gram K (w.split h) w + gram K w (w.split h)))) := by
  have hzero : Tendsto (fun _ : Config 2 w.m => (0 : Config 2 (w.split h).m))
      (shrinking w.m) (shrinking (w.split h).m) :=
    shrinking_iff.mpr ⟨fun j => Fin.elim0 j, Eventually.of_forall fun _ j => Fin.elim0 j⟩
  have hone : weight α (0 : Config 2 (w.split h).m) = 1 := weight_empty α _
  constructor
  · have he : gram K (w.split h) (w.split h) = A (reflected (emit w h) + emit w h) := by
      apply tendsto_nhds_unique ((mixed_limit hl hv hv).comp (hzero.prodMk hzero))
      simp only [Function.comp_def, mixed, hone, Complex.ofReal_one, one_mul, emit_split]
      exact tendsto_const_nhds
    rw [he, mixed, sq]
  · have hleft := (mixed_limit hl hv hw).comp (hzero.prodMk tendsto_id)
    have hright := (mixed_limit hl hw hv).comp (tendsto_id.prodMk hzero)
    refine ((hleft.add hright).const_mul (weight α h : ℂ)).congr fun k => ?_
    simp only [Function.comp_def, id_eq, mixed, hone, Complex.ofReal_one, one_mul, mul_one,
      emit_split]
    ring

private theorem norm_limit {ι : Type*} {L : Filter ι}
    {D C : ι → ℂ} {a : ℂ} (hd : Tendsto D L (𝓝 a)) (hc : Tendsto C L (𝓝 (a + a))) :
    Tendsto (fun h => D h - C h + a) L (𝓝 0) := by
  have ht := (hd.sub hc).add_const a
  rw [show a - (a + a) + a = 0 by ring] at ht
  exact ht

theorem strong (hl : PairLimit A α K) (hn : Nonvanishing A α) : StrongFusion K α := by
  intro w hw
  have hj := mixed_limit hl hw hw
  have hd := hj.comp (tendsto_id.prodMk tendsto_id)
  obtain ⟨c, hc, hb⟩ := hn w hw
  refine ⟨hc.trans_le (ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hd) hb), ?_⟩
  have hf := (split_positive hw).mono fun _ hv => fixed_split hl hw hv
  have he : Tendsto (fun h => (weight α h : ℂ) ^ 2 * gram K (w.split h) (w.split h))
      (shrinking w.m) (𝓝 (gram K w w)) := hd.congr' (hf.mono fun _ h => h.1)
  have hx : Tendsto (fun h => (weight α h : ℂ) *
      (gram K (w.split h) w + gram K w (w.split h)))
      (shrinking w.m) (𝓝 (gram K w w + gram K w w)) := by
    apply iterated (F := fun h k => mixed A α w w h k + mixed A α w w k h)
    · have hs := hj.comp (tendsto_snd.prodMk tendsto_fst)
      exact hj.add hs
    · exact hf.mono fun _ h => h.2
  exact norm_limit he hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
