module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Domain

/-! Integrate all private rows above the raw input, then project that
input onto exactly the integer sites used by the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open MeasureTheory StatisticalMechanics Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Frontier (Ordered)
open Frontier.Letter.Physical
open Frontier.Letter.Physical.TreeLaw (pack unpack data term)
attribute [local instance 2000] indexDecidable stopDecidable TreeLaw.nodeDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A S : Finset L.Index} {α β : ℝ}
    {H : Word B m → Law B} {x y : ↥L.leaf → Word B m}
    {f : (L.Index → B) → ℝ}
variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {r : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G} {η : Pattern 2 L.region}
open Critical
open Experiment.Reading (regroup)
open Recovery.Layer.Band.Tree (child)

open TreeLaw (fixedRows fixed_channel project prices start)
open Shield.Zoom (kernel)

theorem condition (P : Reference.Sensor (Field 2) B) (t : Balance.Track B ρ J b G)
    (ω : Field 2) (f : (L.Index → B) → ℝ) :
    let r := fixedRows P L ρ.kernel ω
    ((r.book t).law η).mean (f ∘ extract b) =
      ((r.book t).law η).mean (fun w => integrate ρ.kernel f (TreeLaw.root (extract b w))) := by
  intro r
  have ht (u : (L.Index → B) → ℝ) :
      ((r.book t).law η).mean (u ∘ extract b) =
        (TreeLaw.start r η).mean (integrate ρ.kernel u) := by
    rw [TreeLaw.project]
    simp_rw [TreeLaw.prices,show TreeLaw.channel ρ.kernel r = fun _ => ρ.kernel from fixed_channel P L _ _]
    rw [← Equiv.sum_comp (unpack L B),Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    unfold integrate Law.mean
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    change (TreeLaw.start r η).mass x * term (fun _ => ρ.kernel) (pack x z) * u (pack x z) =
      (TreeLaw.start r η).mass x * (term (fun _ => ρ.kernel) (pack x z) * u (pack x z))
    rw [mul_assoc]
  refine (ht f).trans ?_
  refine Eq.trans ?_ (ht (integrate ρ.kernel f ∘ TreeLaw.root)).symm
  exact congrArg (TreeLaw.start r η).mean (funext fun x =>
    (((kernel L ρ.kernel).law x).mean_const (integrate ρ.kernel f x)).symm)

variable {V : Finset Site} {w : L.State B U}

def extend (L : Experiment.Layout m) (V : Finset Site) (x : ↥V → B) (z : ↥L.leaf) (d : ↥(box m)) :=
  if h : child m z.val d ∈ V then x ⟨_,h⟩ else Classical.ofNonempty

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem from_pixels (hs : Closed S) (hf : Ordered.Uses S f)
    (hv : pixels L S = V) (x : ↥L.leaf → Word B m)
    {u : ↥V → B} (hu : ∀ (z : ↥L.leaf) d (h : child m z.val d ∈ V), x z d = u ⟨_,h⟩) :
    integrate H f x = integrate H f (extend L V u) := by
  refine depends hs hf ?_
  intro z d hz
  have h : child m z.val d ∈ V :=
    hv ▸ pixel_iff.mpr ⟨(z,d),hz,rfl⟩
  rw [extend,dite_eq_left h,hu z d h]

theorem sample (P : Reference.Sensor (Field 2) B)
    (t : Balance.Track B ρ J b G) (hs : Closed S) (hf : Ordered.Uses S f)
    (hv : pixels L S = V) (ω : Field 2) :
    (((fixedRows P L ρ.kernel ω).book t).law η).mean (f ∘ extract b) =
      (Law.array (fun i : ↥V => P.read ω i.val)).mean (fun x =>
        integrate ρ.kernel f (extend L V x)) := by
  have h (i : ↥V) : ∃ p : Pixel L, L.slot (.inl p) = i.val := by
    obtain ⟨p,_,he⟩ := pixel_iff.mp (hv.symm ▸ i.property : i.val ∈ pixels L S)
    exact ⟨p,he⟩
  choose θ hθ using h
  have hi : Function.Injective θ := fun i j he =>
    Subtype.ext ((hθ i).symm.trans ((congrArg (fun p => L.slot (.inl p)) he).trans (hθ j)))
  let r := fixedRows P L ρ.kernel ω
  have hu (i : ↥V) : r.sensor (θ i).1 (θ i).2 η = P.read ω i.val :=
    congrArg (P.read ω) (hθ i)
  refine (condition P t ω f).trans ?_
  simp_rw [← hu]
  rw [← sensor_mean t r η hi]
  refine congrArg ((r.book t).law η).mean (funext fun w =>
    from_pixels hs hf hv (TreeLaw.root (extract b w)) ?_)
  intro z d hd
  have he : Sum.inl (z,d) = (Sum.inl (θ ⟨_,hd⟩) : L.Index) :=
    L.slot_unique rfl (hθ ⟨_,hd⟩).symm
  exact congrArg (extract b w) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
