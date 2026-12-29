module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Translate

/-! The lattice sequence obtained from a single regular reading is
polynomial as soon as a fixed high energy band is invisible to its
translation difference. Its values on block powers then determine it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Reference Meet.Reading Stress Filter
open Equator.Rigid (normalizedKernel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet Letter.Packet.Field
open Stress.Insertion.Radial (Band band_mono)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap shiftMap_add shiftMap_zero)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {u : Site} {L : Module.Dual ℝ (regular v.fixed)}

theorem forward (L : Module.Dual ℝ (regular v.fixed)) (u : Site)
    (x : regular v.fixed) (k j : ℕ) :
    (fwdDiff (1:ℕ))^[k] (fun n : ℕ =>
      L (shiftMap v.fixed v.homogeneous (n • u) x)) j =
    L (((shiftMap v.fixed v.homogeneous u - 1)^k)
      (shiftMap v.fixed v.homogeneous (j • u) x)) := by
  induction k generalizing L with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    let D := shiftMap v.fixed v.homogeneous u - 1
    have hd : fwdDiff (1:ℕ) (fun n : ℕ => L (shiftMap v.fixed v.homogeneous (n • u) x)) =
        fun n : ℕ => (L.comp D) (shiftMap v.fixed v.homogeneous (n • u) x) := by
      funext n
      rw [fwdDiff,add_smul,one_smul,add_comm (n • u),shiftMap_add,← map_sub]
      rfl
    rw [Function.iterate_succ_apply,hd,ih,pow_succ']
    rfl

def Kills (v : Model Q Δ m A) (u : Site) (L : Module.Dual ℝ (regular v.fixed)) : Prop :=
  ∃ B : ℝ, ∀ (n : ℕ) (f : (↥(box n) → A) → ℝ) (x : regular v.fixed),
    x.val = (Hilbert.tests v.q).expand (box n) f →
    (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
    L (shiftMap v.fixed v.homogeneous u x) = L x

theorem Kills.table_eq (h : Kills v u L)
    {n : ℕ} {f : (↥(box n) → A) → ℝ}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f)
    (ht : Tendsto (fun t : ℕ => L (shiftMap v.fixed v.homogeneous ((width m)^t • u) x))
      atTop (𝓝 (L x))) :
    L (shiftMap v.fixed v.homogeneous u x) = L x := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_ge B
  let P := fun j : ℕ => L (shiftMap v.fixed v.homogeneous (j • u) x)
  have hp : (fwdDiff (1:ℕ))^[k+1+1] P = 0 := by
    funext j
    have he : ∃ N : ℕ, ∃ g : (↥(box N) → A) → ℝ,
        (shiftMap v.fixed v.homogeneous (j • u) x).val =
          (Hilbert.tests v.q).expand (box N) g := by
      obtain ⟨c,hc⟩ := exists_nat_ge ‖j • u‖
      obtain ⟨g,hg,_⟩ := Low.Observation.shifted hx (j • u) hc
      exact ⟨_,g,hg⟩
    obtain ⟨_,_,hg⟩ := he
    obtain ⟨N,y,hy,hh⟩ := tower hg u k
    have hz := hB N y _ hy ((Submodule.orthogonal_le (band_mono hk)) hh)
    unfold P
    rw [forward,pow_succ']
    change L (shiftMap v.fixed v.homogeneous u _ - _) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hz
  have hw : 1 < width m := by exact_mod_cast (one_lt_two.trans v.wide)
  have hc := constant_of_forwardDiff hp (tendsto_pow_atTop_atTop_of_one_lt hw) ht 1
  simpa only [P,one_smul] using hc

theorem Kills.invariant (h : Kills v u L)
    (hL : Controlled (L.comp (shiftMap v.fixed v.homogeneous u - 1)))
    (ht : ∀ y, Tendsto (fun t : ℕ =>
      L (shiftMap v.fixed v.homogeneous ((width m)^t • u) y)) atTop (𝓝 (L y)))
    (x : regular v.fixed) :
    L (shiftMap v.fixed v.homogeneous u x) = L x := by
  have he (j : ℕ) : L.comp (shiftMap v.fixed v.homogeneous u - 1) (piece x j) = 0 := by
    obtain ⟨_,hf⟩ := v.representative _ (piece_local x j)
    change L (shiftMap v.fixed v.homogeneous u (piece x j) - piece x j) = 0
    rw [map_sub,h.table_eq hf (ht _),sub_self]
  have hz := (piece_absolute x).killed hL he
  rw [piece_sum] at hz
  change L (shiftMap v.fixed v.homogeneous u x - x) = 0 at hz
  rw [map_sub,sub_eq_zero] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
