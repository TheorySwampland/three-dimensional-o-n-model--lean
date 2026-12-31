module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Average.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Order.Compact

/-! A single subnet for every site, layer and word, with the same trial tariff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}
    {t : Tariff} {F : LocalArray A} {v : Site}

variable {ι : Type*} {l : Filter ι} {Y : ι → LocalArray A}

omit [Nonempty A] in
theorem entry_bound (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d)
    {f : Layers A} (hf : Decays p k d D f) (r : ℕ) (x : Word A r) :
    |f r x| ≤ D / entries p (box r) x := by
  rw [le_div_iff₀ (hp _ _),mul_comm]
  have h := word_moment hp (box r) (f r) (k := 1) one_pos
  change (∑ z, entries p (box r) z * |f r z|^1) = layer_size p 1 f r ^ 1 at h
  simp only [pow_one] at h
  have hb : layer_size p 1 f r ≤ D := by
    simpa only [sum_singleton] using Feedback.layer_total hd (hf.mono hk le_rfl le_rfl) {r}
  exact (single_le_sum (f := fun z => entries p (box r) z * |f r z|)
    (fun z _ => mul_nonneg (hp _ _).le (abs_nonneg _)) (mem_univ x)).trans (h.le.trans hb)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem area_limit (hy : ∀ v r x, Tendsto (fun i => Y i v r x) l (𝓝 (F v r x)))
    (v : Site) (L n : ℕ) (x : Word A R) :
    Tendsto (fun i => area (Y i) v L n x) l (𝓝 (area F v L n x)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => hy _ _ _

theorem Valid.limit [l.NeBot] (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k)
    (h : ∀ᶠ i in l, Valid p t k d D (Y i))
    (hy : ∀ v r x, Tendsto (fun i => Y i v r x) l (𝓝 (F v r x))) :
    Valid p t k d D F := by
  refine ⟨fun v => Contact.decays_limit (p := fun _ => p) (fun _ _ => tendsto_const_nhds)
    (fun _ => hp) hp hk (h.mono fun _ hi => hi.tail v) (hy v),?_⟩
  intro v L hL R hR B hB ξ he
  refine le_of_tendsto (f := fun i => payment ξ (fun x z =>
    max 0 (loss p (Y i) v L (3*R+2*L) x z))) ?_
    (h.mono fun _ hi => hi.trial v L hL R hR B hB ξ he)
  refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun z _ => ?_
  exact tendsto_const_nhds.mul (tendsto_const_nhds.max
    (((area_limit hy v L _ x).sub (area_limit hy v L _ z)).sub tendsto_const_nhds))

theorem compact (u : Ultrafilter ι) (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k)
    (hd : 0 < d) (h : ∀ i, Valid p t k d D (Y i)) :
    ∃ F, Valid p t k d D F ∧
      ∀ v r x, Tendsto (fun i => Y i v r x) (u : Filter ι) (𝓝 (F v r x)) := by
  have hx (v : Site) (r : ℕ) (x : Word A r) :
      ∃ a, Tendsto (fun i => Y i v r x) (u : Filter ι) (𝓝 a) := by
    let B := D / entries p (box r) x
    have hb : ∀ᶠ i in (u : Filter ι), Y i v r x ∈ Set.Icc (-B) B :=
      .of_forall fun i => abs_le.mp (entry_bound hp hk hd ((h i).tail v) r x)
    obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds
      (u.map fun i => Y i v r x) (le_principal_iff.mpr hb)
    exact ⟨a,ha⟩
  choose F hF using hx
  exact ⟨F,Valid.limit hp hk (.of_forall h) hF,hF⟩

end Seed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
