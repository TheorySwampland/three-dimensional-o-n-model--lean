module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Chart
public import UniqueCFT.Geometry.Sector.Wedge
import Mathlib.Tactic.Linarith

/-! The null origin of the outer wedge may be changed with the same
half-turn and vertical translations used in the physical chart.
Reflection reverses the nesting of two translated parabolic cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Sector Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {s T : ℝ}

/-- A vacuum-preserving change of origin in the first null coordinate. -/
structure Shift (G : Ground E) where
  op : ℝ → Motion E
  vacuum : ∀ s, op s G.vacuum = G.vacuum
  image : ∀ s V, IsOpen V →
    conjugate (op s) (G.net.alg V) = G.net.alg (shifted (s,0,0) V)

private theorem half_open {V : Region} (hv : IsOpen V) : IsOpen (halfTurn '' V) := by
  have h : halfTurn '' V = halfTurn ⁻¹' V := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      rwa [mem_preimage, halfTurn_twice]
    · exact fun hp => ⟨halfTurn p,hp,halfTurn_twice p⟩
  rw [h]
  exact hv.preimage (by unfold halfTurn; fun_prop)

private theorem vertical_shift (s : ℝ) (V : Region) :
    nullMove 0 0 s '' V = shifted (0,0,-s) V := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa [nullMove, shifted] using hq
  · exact fun hp => ⟨p + (0,0,-s),hp,by ext <;> simp [nullMove]⟩

def changeOrigin (K : Kinematics G) {W : Motion E} (hW : W G.vacuum = G.vacuum)
    (hw : ∀ V : Region, IsOpen V → conjugate W (G.net.alg V) = G.net.alg (halfTurn '' V)) :
    Shift G where
  op s := W * (K.weyl.vertical s * W)
  vacuum s := by
    change W (K.weyl.vertical s (W G.vacuum)) = _
    rw [hW, K.vacuum_vertical, hW]
  image s V hv := by
    rw [conjugate_mul, conjugate_mul, hw V hv, K.vertical_image s _ (half_open hv),
      vertical_shift, hw _ (isOpen_shifted (half_open hv) _)]
    apply congrArg G.net.alg
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨r,hr,he⟩ := (show q + (0,0,-s) ∈ halfTurn '' V from hq)
      have he' : halfTurn q + (s,0,0) = r := by
        rw [← halfTurn_twice r,he]
        ext <;> simp [halfTurn, add_comm]
      change halfTurn q + (s,0,0) ∈ V
      rwa [he']
    · intro hp
      refine ⟨halfTurn p, ?_, halfTurn_twice p⟩
      exact ⟨p + (s,0,0),hp,by ext <;> simp [halfTurn]; ring⟩

theorem Shift.base (H : Shift G) (s : ℝ) :
    conjugate (H.op s) (G.net.cut 0) = G.net.alg (wedge s 0 0) := by
  rw [Net.cut, H.image _ _ (isOpen_region _), wedge_zero]
  change G.net.alg (shifted (s,0,0) (region (const 0))) = _
  rw [region_const]
  apply congrArg G.net.alg
  ext p
  simp only [shifted,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,add_zero]
  exact and_congr_left fun _ => by constructor <;> intro h <;> linarith only [h]

def oppositeCut (T a : ℝ) : Region :=
  shifted (T,0,0) (reflect ⁻¹' region (quad a))

theorem opposite_le (hT : 0 < T) (hs : 0 < s) (hst : s ≤ T) :
    oppositeCut T T⁻¹ ⊆ oppositeCut s (2*T)⁻¹ := by
  unfold oppositeCut
  rw [region_quad hT,region_quad (mul_pos two_pos hT)]
  intro p hp
  simp only [shifted,mem_ofPred_eq,mem_preimage,reflect,future,Prod.fst_add,Prod.snd_add,
    add_zero,sub_zero] at hp ⊢
  obtain ⟨hl,hu,hv⟩ := hp
  exact ⟨by linarith only [hl,hst], by linarith only [hu,hs], hv.trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [hs])
      (pos_of_mul_pos_left ((sq_nonneg _).trans_lt hv) (sub_pos.mpr hu).le).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
end
