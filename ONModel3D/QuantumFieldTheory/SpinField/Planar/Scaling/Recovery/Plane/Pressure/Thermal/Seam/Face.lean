module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Surgery.Piece

/-! A spatial face and the corresponding face on the disjoint
periodic tiles use identical edge addresses in the lifted chart.
The transverse reflection can alter only the far side of the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram


open XY.Current (internalBonds mem_internal)

namespace Seam

variable {I : Type} [Fintype I] {D : Shape I} {L : ℕ+}

private theorem vertical_iff {s : Gluing D} {j : Fin 2} {n : ℕ}
    (b : Band s j n) (c : Time (· + 1 : ZMod L.val → ZMod L.val) n)
    {e : LatticeBond} (he : e ∈ internalBonds (box n)) :
    (b.unfolding c).index e ∈ vertical D L ↔ e.2 = j.succ ∧ b.x + e.1 j.succ = 0 := by
  have hx := (mem_internal.mp he).1
  rcases e with ⟨x,a⟩
  change (b.unfolding c).index (x,a) ∈ vertical D L ↔ a = j.succ ∧ b.x + x j.succ = 0
  by_cases ha : a = j.succ
  · subst a
    rw [b.index_normal,mem_vertical]
    have he' := b.last_iff (x (other j).succ) (point_bound hx j.succ)
    constructor
    · rintro ⟨k,hk,hcut⟩
      have hk' : j = k := Fin.succ_inj.mp hk
      subst k
      exact ⟨rfl,he'.mp hcut⟩
    exact fun h => ⟨j,rfl,he'.mpr h.2⟩
  refine iff_of_false ?_ (fun h => ha h.1)
  intro h
  obtain ⟨k,hk,hcut⟩ := mem_vertical.mp h
  change a = k.succ at hk
  rcases either_axis j k with rfl|rfl
  · exact ha hk
  let z := (b.unfolding c).base (x,a)
  have hz : z ∈ box n := (b.unfolding c).base_mem he
  exact (b.tangent_inner (z j.succ) (point_bound hz (other j).succ)).not_ge hcut

private theorem same_address (s s' : Gluing D) (i : I) (j : Fin 2)
    (p : Piece (D i (other j)).val L.val) (hp : p.Vertical) (hr : 0 < p.r)
    (hs : ∀ i j, 16*p.r ≤ (D i j).val)
    (c : Time (· + 1 : ZMod L.val → ZMod L.val) (4*p.r))
    {e : LatticeBond} (he : e ∈ internalBonds (box (4*p.r)))
    (hcut : ((Band.vertical s i j p hp hr hs).unfolding c).index e ∈ vertical D L) :
    ((Band.vertical s i j p hp hr hs).unfolding c).index e =
      ((Band.vertical s' i j p hp hr hs).unfolding c).index e := by
  obtain ⟨x,a⟩ := e
  obtain ⟨ha,hx⟩ := (vertical_iff _ _ he).mp hcut
  change a = j.succ at ha
  subst a
  rw [Band.index_normal,Band.index_normal]
  exact Prod.ext (Prod.ext rfl
    (Band.vertical_at_cut s s' i j p hp hr hs hx (x (other j).succ)).symm) rfl

private theorem near_vertical (s : Gluing D) (i : I) (j : Fin 2)
    (p : Piece (D i (other j)).val L.val) (hp : p.Vertical) (hr : 0 < p.r)
    (hs : ∀ i j, 16*p.r ≤ (D i j).val) (ht : 2*(4*p.r) < L.val)
    {e : SpatialEdge D L} (he : e ∈ face D L i j p) :
    ∃ b : ↥(internalBonds (box (4*p.r))),
      ((Band.vertical s i j p hp hr hs).unfolding (Time.single L ht p.y)).index b.val = e ∧
        b.val ∈ internalBonds (box (p.r+1)) := by
  rcases e with ⟨⟨z,c⟩,a⟩
  obtain ⟨ha,hci,hend,hp'⟩ := mem_face.mp he
  change a = j.succ at ha
  subst a
  obtain ⟨u,v,hu,hv,hc,hz⟩ := Band.vertical_covers s i j p hp hr hs ht c z hci hend hp'
  let x := offset j u 0 v
  have hx : x ∈ box p.r := offset_mem j hu (within_zero _) hv
  obtain ⟨h₁,h₂⟩ := offset_bond hr hx j.succ
  refine ⟨⟨(x,j.succ),h₁⟩,?_,h₂⟩
  change ((Band.vertical s i j p hp hr hs).unfolding (Time.single L ht p.y)).index
    (x,j.succ) = ((z,c),j.succ)
  rw [Band.index_normal]
  simp only [Band.point,x,offset_time,offset_normal,offset_tangent,hc,hz]

theorem vertical_piece [DecidableEq I] (D : Shape I) (s : Gluing D) (L : ℕ+)
    (i : I) (j : Fin 2) (p : Piece (D i (other j)).val L.val)
    (hp : p.Vertical) (hr : 0 < p.r) (hs : ∀ i j, 16*p.r ≤ (D i j).val)
    (ht : 16*p.r ≤ L.val) :
    Network.SurgeryPiece
      (period (· + 1 : ZMod L.val → ZMod L.val) (s.step 0) (s.step 1))
      (period (· + 1 : ZMod L.val → ZMod L.val) ((Gluing.flat D).step 0) ((Gluing.flat D).step 1))
      (vertical D L) (face D L i j p) := by
  have hL : 2*(4*p.r) < L.val := by omega
  let c := Time.single L hL p.y
  let b (g : Gluing D) := Band.vertical g i j p hp hr hs
  let f := Gluing.flat D
  have hstep : Function.Injective (· + 1 : ZMod L.val → ZMod L.val) :=
    fun _ _ he => add_right_cancel he
  have hpos : 0 < 4*p.r := by omega
  refine Or.inr ⟨p.r,hr,((b s).unfolding c).chart,((b f).unfolding c).chart,
    (b s).sealed c hpos hstep,(b f).sealed c hpos hstep,?_,?_,?_⟩
  · intro e
    exact (vertical_iff (b s) c e.property).trans (vertical_iff (b f) c e.property).symm
  · exact fun e => same_address s f i j p hp hr hs c e.property
  exact fun _ he => near_vertical s i j p hp hr hs hL he

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
