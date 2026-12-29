module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Gradient

/-! The inside logarithm and the whole logarithm have the same one-site differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Finset Reference
open Meet.Reading (Hilbert Tests project)
open Meet.Restart
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {m : ℕ} {i : Site}

def whole (p : Letters A) (N : ℕ) : Hilbert p :=
  (Hilbert.tests p).expand (box N) fun x => Real.log (entries p (box N) x)

theorem inside_difference (hp : ∀ S x, 0 < entries p S x) (hi : i ∈ box m) (N : ℕ) :
    Layer.difference p i (inside_stage p m N) = Layer.difference p i (whole p N) := by
  let W := box N \ box m
  let h : W ⊆ box N := sdiff_subset
  let f (y : ↥W → A) := Real.log (entries p W y)
  have he : inside_stage p m N = whole p N - (Hilbert.tests p).expand W f := by
    rw [inside_stage, whole, (Hilbert.tests p).expand_refine h, Tests.expand_sub]
    refine congrArg ((Hilbert.tests p).expand (box N)) (funext fun x => ?_)
    exact Real.log_div (hp (box N) x).ne' (hp W (project h x)).ne'
  have hout : i ∉ W := fun hm => (mem_sdiff.mp hm).2 hi
  have hf : Layer.difference p i ((Hilbert.tests p).expand W f) = 0 :=
    sub_eq_zero.mpr (LocalTest.condition_expand hout f).symm
  rw [he, map_sub, hf, sub_zero]

/-- A vector supplies the limit of the actual finite-box one-site differences. -/
def supplies (p : Letters A) (i : Site) (X : Hilbert p) : Prop :=
  Tendsto (fun N : ℕ => Layer.difference p i (whole p N)) atTop (𝓝 (Layer.difference p i X))

theorem supplies_fixed (hp : ∀ S x, 0 < entries p S x) {L X : Hilbert p}
    (hL : Tendsto (inside_stage p m) atTop (𝓝 L))
    (hX : ∀ i ∈ box m, supplies p i X) :
    ∀ i ∈ box m, LocalTest.condition p i (L - X) = L - X := by
  intro i hi
  have ht := ((Layer.difference p i).continuous.tendsto L).comp hL
  have hs : Tendsto (fun N => Layer.difference p i (whole p N)) atTop (𝓝 (Layer.difference p i L)) :=
    ht.congr fun N => inside_difference hp hi N
  have he := tendsto_nhds_unique hs (hX i hi)
  have hz : Layer.difference p i (L - X) = 0 := by rw [map_sub, he, sub_self]
  exact (sub_eq_zero.mp hz).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
