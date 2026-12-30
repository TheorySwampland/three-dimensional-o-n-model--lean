module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Block

/-! Regroup any finite family of cells by an exact permutation of its children. This also identifies the source of an approximated route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open Recovery.Layer.Band.Tree (grouped child child_mem combine)

variable {A : Type} {m L n h : ℕ} {S : Finset Site}

def address (m : ℕ) (S : Finset Site) : ↥S × ↥(box m) ≃ ↥(region 0 m S) where
  toFun x := ⟨child m x.1.val x.2,Block.mem_region.mpr (by
    rw [Block.mem_tile.mp (child_mem m x.1.val x.2)]
    exact x.1.property)⟩
  invFun j := (⟨Block.index 0 m j.val,Block.mem_region.mp j.property⟩,
    Recovery.Layer.Band.Tree.offset m j.val)
  left_inv := by
    rintro ⟨i,d⟩
    have he := Block.mem_tile.mp (child_mem m i.val d)
    refine Prod.ext (Subtype.ext he) (Subtype.ext ?_)
    change child m i.val d - width m • Block.index 0 m (child m i.val d) = d.val
    rw [he,child,add_sub_cancel_left]
  right_inv _ := Subtype.ext (add_sub_cancel _ _)

def pack (m : ℕ) (S : Finset Site) :
    Pattern A (region 0 m S) ≃ Pattern (Word A m) S where
  toFun x i d := x (address m S (i,d))
  invFun z j := z ((address m S).symm j).1 ((address m S).symm j).2
  left_inv := by intro x; funext j; simp
  right_inv := by intro z; funext i d; simp

theorem region_inside (i : Site) (hn : combine h m ≤ n) :
    Inside (region 0 m (window h i)) (Block.center 0 m i) n := by
  intro j hj
  have hmem : j ∈ Block.ball 0 m i h := Block.mem_ball.mpr (Block.mem_region.mp hj)
  exact Critical.Cut.box_subset hn (window_iff.mp hmem)

theorem region_image (W : Finset Site) (m : ℕ) :
    W ⊆ region 0 m (W.image (Block.index 0 m)) :=
  fun _ hj => Block.mem_region.mpr (mem_image_of_mem _ hj)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {p q : Letters A} {a b : Letters (Word A m)}

omit [Nonempty A] in
theorem grouped_entries (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L)
    (y : Pattern (Word A m) S) :
    entries (signalLaw ν (grouped P m)) S y = entries (signalLaw ν P) (region 0 m S)
      ((pack m S).symm y) := by
  rw [signal_entries,signal_entries]
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  have he := Fintype.prod_equiv (address m S)
    (fun x => (P.read σ (child m x.1.val x.2)).mass (y x.1 x.2))
    (fun j => (P.read σ j.val).mass ((pack m S).symm y j)) (fun x => by
      simp only [pack,Equiv.coe_fn_symm_mk,Equiv.symm_apply_apply]
      rfl)
  rw [Fintype.prod_prod_type] at he
  exact he

def Packed (p : Letters A) (a : Letters (Word A m)) : Prop :=
  ∀ S y, entries a S y = entries p (region 0 m S) ((pack m S).symm y)

theorem Approximation.regroup {r : Route A (Word A m)} {η : ℝ}
    (w : Approximation ν m r η p q) :
    ∃ a : Letters (Word A m), Packed p a ∧ Source ν r η a q := by
  let _ : w.f.NeBot := w.live
  let t : Reference.Table (Word A m) := fun S y =>
    entries p (region 0 m S) ((pack m S).symm y)
  have ht : ∀ S y, Tendsto (fun i => entries (signalLaw ν (grouped (w.P i) m)) S y)
      w.f (𝓝 (t S y)) := by
    intro S y
    simp_rw [grouped_entries]
    exact w.source _ _
  obtain ⟨a,ha,h⟩ := realizes_limit ht
  refine ⟨a,fun S y => congrFun (congrFun ha S) y,w.I,w.f,w.live,fun i => combine m (w.L i),
    fun i => grouped (w.P i) m,?_,h,w.target⟩
  exact w.valid.mono fun _ hi => ⟨Carrier.Tier.grouped_repeated hi.1 m,hi.2⟩

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem Packed.strict (h : Packed p a) (hp : Strict p) : Strict a :=
  fun S y => (hp _ _).trans_eq (h S y).symm

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem Packed.sum (h : Packed p a) (g : Pattern (Word A m) S → ℝ) :
    (∑ x, entries p (region 0 m S) x * g (pack m S x)) =
      ∑ y, entries a S y * g y := by
  rw [← (pack m S).symm.sum_comp (fun x => entries p (region 0 m S) x * g (pack m S x))]
  simp only [h S,Equiv.apply_symm_apply]

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem Packed.realizes (l : Packed p a) (r : Packed q b) (S : Finset Site) :
    Realizes (data p q (region 0 m S)) (data a b S) (pack m S) id where
  maps _ _ := attained_id _
  left := l.sum
  right := r.sum

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem Packed.unpacks (l : Packed p a) (r : Packed q b) (S : Finset Site)
    (hp : Strict a) (hq : Strict b) :
    Realizes (data a b S) (data p q (region 0 m S)) (pack m S).symm id := by
  have hr := ((l.realizes r S).reverse
    ⟨fun _ _ => hp _ _,fun _ _ => hq _ _⟩).map (pack m S).symm
  have he : (pack (A := A) m S).symm ∘ pack m S = id := funext fun _ => Equiv.symm_apply_apply _ _
  rw [he] at hr
  exact hr

omit [Nonempty A] in
theorem Packed.near (l : Packed p a) (r : Packed q b) (hp : Homogeneous p) (hq : Homogeneous q)
    (hn : combine h m ≤ n) : Near (data p q (box n)) a b h := by
  intro i
  have hw := region_inside i hn
  have he : Realizes (data p q (box n)) (data p q _) (crop hw) id :=
    ⟨fun _ _ => attained_id _,moved_sum hp hw,moved_sum hq hw⟩
  exact he.readable.trans (l.realizes r _).readable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
