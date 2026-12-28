module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Representative

/-! # The shared sign labels are exactly the active components -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

theorem key_subset (hu : U ⊆ A) : key Ω U B ω i ⊆ region Ω A :=
  fun _ hx => mem_region.mpr (hu (Tail.active_reaches (mem_region.mp hx)).1)

theorem key_card_one (hu : U ⊆ Ω) (B : Finset Site) (ω : BondState A) (i : Fin 2) :
    (key Ω U B ω i).card = (Tail.active U B ω i).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · exact fun _ hx => mem_region.mp hx
  · exact fun _ _ _ _ h => Subtype.ext h
  intro x hx
  exact ⟨⟨x,hu (Tail.active_reaches hx).1⟩,mem_region.mpr hx,rfl⟩

theorem key_card (hu : U ⊆ Ω) (B : Finset Site) (ω : BondState A) :
    (key Ω U B ω 0).card + (key Ω U B ω 1).card = Tail.count U B ω := by
  rw [key_card_one hu,key_card_one hu,Tail.count,Fin.sum_univ_two]

variable (o : ↥Ω)

theorem q_contact (ha : A ⊆ Ω) (U : Finset Site) (ω : BondState A) (i : Fin 2)
    {j : ↥Ω} (hj : j ∈ region Ω A) :
    connected ω i j.val (q o U ω i j).val := by
  rw [q_val o ha j hj]
  exact root_link ..

theorem q_eq {j k : ↥Ω} (h : connected ω i j.val k.val) :
    q o U ω i j = q o U ω i k := congrArg (WallGate.index o) (root_eq h)

theorem intersection (ha : A ⊆ Ω) (hu : U ⊆ A) (hb : B ⊆ A)
    (ω : BondState A) (i : Fin 2) :
    labels o U ω i U ∩ labels o U ω i B = key Ω U B ω i := by
  ext j
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h₂
    have hh := q_contact o ha U ω i (region_mono hb hy)
    rw [he] at hh
    have hxy := Band.trans (q_contact o ha U ω i (region_mono hu hx)) (Band.symm hh)
    rw [key,mem_region,q_val o ha x (region_mono hu hx),root_at (mem_region.mp hx)]
    exact Tail.active_mem (mem_region.mp hx) ⟨_,mem_region.mp hy,hxy⟩
  intro hj
  have hj' : j.val ∈ Tail.active U B ω i := mem_region.mp hj
  obtain ⟨hx,y,hy,he⟩ := Tail.active_reaches hj'
  have hx' : j ∈ region Ω U := mem_region.mpr hx
  have eq : q o U ω i j = j := by
    apply Subtype.ext
    rw [q_val o ha j (region_mono hu hx'),root_at hx,Tail.active_fix hj']
  let k : ↥Ω := ⟨y,ha (hb hy)⟩
  exact ⟨Finset.mem_image.mpr ⟨j,hx',eq⟩,Finset.mem_image.mpr
    ⟨k,mem_region.mpr hy,(q_eq o (U := U) (j := j) (k := k) he).symm.trans eq⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
