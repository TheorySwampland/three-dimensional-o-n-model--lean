module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Target

/-! Lift a latitude-by-latitude geometry proof to a family
of aligned charts. All the radii in a long comparison arise from
actual disk crossings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Real Set
open Bow.Contact (Panel Target line_gain single)
open Bow.Fan (front back convexChart concaveChart pairChart)
open Latitude (belt)

def Pattern (u β w l : ℝ) (d : ℝ → ℝ) := ∀ θ ∈ belt, Panel θ (d θ) u β w l

variable {u β w l : ℝ} {d : ℝ → ℝ}

theorem Pattern.broad (p : Pattern u β w l d) (b v s : ℝ) :
    Clip.Broad (fun θ => Fan.line b (front θ (d θ) b v) (back θ (d θ) b s)) := by
  intro θ ht
  have h := (p θ ht).scene
  exact ⟨Fan.wide ht h.turn b (b+v) (b+s),fun _ hr => Fan.sector (h.view hr) b (b+v) (b+s)⟩

theorem Pattern.outer (p : Pattern u β w l d) (t : Target) (b : ℝ) :
    Long β w l (outside d b (b+u)) (outside d (b-u) b) := by
  refine ⟨fun θ => convexChart θ (d θ) b u,?_,p.broad b 0 u⟩
  intro θ ht
  have e := p θ ht
  have h := e.scene.turn
  exact e.long (e.scene.interval (by norm_num) b)
    (line_gain ht h b (b+0) (b+u)) (Contact.outer ht h _ _) (Contact.outer ht h _ _)
    (p.broad b 0 u θ ht).1 (t _ _ _ _ _ _ b e).outer

theorem Pattern.inner (p : Pattern u β w l d) (t : Target) (b : ℝ) :
    Long β w l (inside d b (b+u)) (inside d (b-u) b) := by
  refine ⟨fun θ => concaveChart θ (d θ) b u,?_,p.broad b u 0⟩
  intro θ ht
  have e := p θ ht
  have h := e.scene.turn
  exact e.long (e.scene.intersection (by norm_num) b)
    (line_gain ht h b (b+u) (b+0)) (Contact.inner ht h _ _) (Contact.inner ht h _ _)
    (p.broad b u 0 θ ht).1 (t _ _ _ _ _ _ b e).inner

theorem Pattern.joined (p : Pattern u β w l d) (t : Target) (b : ℝ) :
    Long β w l (combine d b (b+u)) (combine d (b-u) b) := by
  refine ⟨fun θ => convexChart θ (d θ) b u,?_,p.broad b 0 u⟩
  intro θ ht
  have e := p θ ht
  have h := e.scene.turn
  have hc := single ht h
  exact e.long (e.scene.endpoints (by norm_num) b)
    (line_gain ht h b (b+0) (b+u)) ((hc _).union (hc _)) ((hc _).union (hc _))
    (p.broad b 0 u θ ht).1 (t _ _ _ _ _ _ b e).joined

theorem Pattern.met (p : Pattern u β w l d) (t : Target) (b : ℝ) :
    Long β w l (overlap d b (b+u)) (overlap d (b-u) b) := by
  refine ⟨fun θ => concaveChart θ (d θ) b u,?_,p.broad b u 0⟩
  intro θ ht
  have e := p θ ht
  have h := e.scene.turn
  have hc := single ht h
  exact e.long (e.scene.meet_ends (by norm_num) b)
    (line_gain ht h b (b+u) (b+0)) ((hc _).inter (hc _)) ((hc _).inter (hc _))
    (p.broad b u 0 θ ht).1 (t _ _ _ _ _ _ b e).met

theorem Pattern.pair (p : Pattern u β w l d) (t : Target) (b : ℝ) (hu : u ≤ π/2) :
    Long β w l (piece d (b+u)) (piece d (b-u)) := by
  refine ⟨fun θ => pairChart θ (d θ) b u,?_,p.broad b u u⟩
  intro θ ht
  have e := p θ ht
  have h := e.scene.turn
  exact e.long (e.scene.pair_disks (by norm_num) b)
    (line_gain ht h b (b+u) (b+u)) (single ht h _) (single ht h _)
    (p.broad b u u θ ht).1 ((t _ _ _ _ _ _ b e).pair hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
