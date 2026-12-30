module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Opposite
public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Recenter both factors of a positive pair about a prescribed
plane. A pair is defined at every spacing. On separated boxes
its factors are the two required translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open scoped Classical Topology

def shiftRead (a : ℤ) (F : Wall.Observable) : Wall.Observable :=
  ⟨fun σ => F (shift (Pi.single 2 a) σ),F.continuous.comp (continuous_shift _)⟩

def displace (c : ℤ) (n v : ℕ) (p : Pair) : Pair :=
  if h : ∃ q : Pair, q.X = shiftRead (c+n-2*(v:ℤ)) p.X ∧ q.Y = shiftRead (c-n) p.Y then
    h.choose
  else p

def localBoxAt (a : ℤ) (r : ℕ) := move (Pi.single 2 a) (box r)

structure TwoSites (p : Pair) (c : ℤ) (n r : ℕ) : Prop where
  top : DependsOn p.X (localBoxAt (c+n) r : Set Site)
  bottom : DependsOn p.Y (localBoxAt (c-n) r : Set Site)
  gap : r < n

variable {p : Pair} {n r v : ℕ} {c : ℤ}

theorem displace_zero (c : ℤ) (n v : ℕ) (h : p.X = 1 ∧ p.Y = 1) :
    (displace c n v p).X = 1 ∧ (displace c n v p).Y = 1 := by
  unfold displace
  split
  · rename_i he
    rw [he.choose_spec.1,he.choose_spec.2,h.1,h.2]
    exact ⟨ContinuousMap.ext fun _ => rfl,ContinuousMap.ext fun _ => rfl⟩
  exact h

theorem raise_on {a : ℤ} {F : Wall.Observable}
    (hf : DependsOn F (localBoxAt a r : Set Site)) (b : ℤ) :
    DependsOn (shiftRead (b-a) F) (localBoxAt b r : Set Site) := by
  intro σ τ he
  refine hf fun x hx => he ((Pi.single 2 (b-a) : Site) + x) ?_
  refine Stiffness.Geometry.mem_move_box.mpr fun i => ?_
  have ht := Stiffness.Geometry.mem_move_box.mp hx i
  simp only [Pi.add_apply,Pi.single_apply,abs_le] at ht ⊢
  split_ifs at ht ⊢ <;> omega

private theorem prepare (h : Spans p r v) (c : ℤ) (n : ℕ) :
    DependsOn (shiftRead (c+n-2*(v:ℤ)) (exchange p).X) (localBoxAt (c+n) r : Set Site) ∧
    DependsOn (shiftRead (c-n) (exchange p).Y) (localBoxAt (c-n) r : Set Site) := by
  rw [h.exchange_eq.1,h.exchange_eq.2]
  refine ⟨raise_on (a := 2*(v:ℤ)) h.far _,?_⟩
  have h₀ : localBoxAt 0 r = box r := by
    ext x
    rw [localBoxAt,Stiffness.Geometry.mem_move_box,Pressure.box_mem_iff]
    simp [abs_le]
  have ht : DependsOn p.X (localBoxAt 0 r : Set Site) := h₀.symm ▸ h.near
  simpa only [sub_zero] using raise_on ht (c-n)

theorem displace_spec (h : Spans p r v) (c : ℤ) (hn : r < n) :
    let q := displace c n v (exchange p)
    q.X = shiftRead (c+n-2*(v:ℤ)) (exchange p).X ∧ q.Y = shiftRead (c-n) (exchange p).Y ∧
      TwoSites q c n r := by
  obtain ⟨hu,hd⟩ := prepare h c n
  have ht : neighborhood (localBoxAt (c+n) r) ⊆ localBoxAt (c+n) (r+1) :=
    (XY.Current.Packing.neighborhood_move_subset _ _).trans
      (Finset.map_subset_map.mpr (Critical.Activation.neighborhood_box r))
  have hs : (localBoxAt (c-n) r : Set Site) ⊆ (localBoxAt (c+n) (r+1) : Set Site)ᶜ := by
    intro x hx hy
    have h₁ := Stiffness.Geometry.mem_move_box.mp hx 2
    have h₂ := Stiffness.Geometry.mem_move_box.mp hy 2
    rw [Pi.single_eq_same,abs_le] at h₁ h₂
    omega
  have he : ∃ q : Pair, q.X = shiftRead (c+n-2*(v:ℤ)) (exchange p).X ∧
      q.Y = shiftRead (c-n) (exchange p).Y :=
    ⟨⟨_,_,ht,_,_,hu,hd.mono hs,fun _ => (exchange p).near_nonneg _,
      fun _ => (exchange p).far_nonneg _⟩,rfl,rfl⟩
  dsimp only [displace]
  rw [dite_eq_left he]
  exact ⟨he.choose_spec.1,he.choose_spec.2,
    ⟨by rw [he.choose_spec.1]; exact hu,by rw [he.choose_spec.2]; exact hd,hn⟩⟩

theorem TwoSites.sides (h : TwoSites p c n r) :
    DependsOn p.X (Stiffness.Markov.upper 2 c) ∧ DependsOn p.Y (Stiffness.Markov.lower 2 c) := by
  have hn := h.gap
  refine ⟨h.top.mono (fun x hx => ?_),h.bottom.mono (fun x hx => ?_)⟩
  · have ht := Stiffness.Geometry.mem_move_box.mp hx 2
    rw [Pi.single_eq_same,abs_le] at ht
    change c ≤ x 2
    omega
  have ht := Stiffness.Geometry.mem_move_box.mp hx 2
  rw [Pi.single_eq_same,abs_le] at ht
  change x 2 ≤ c
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
