module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Sight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Vanishing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Identify
import Mathlib.Tactic.Linarith

/-! Apply the one common annihilator at its physical stride. The same remainder operator is used for every order, exterior and dual coordinate at the selected jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Module
open Mark.Book (Remote)

variable {γ : ℝ} {A : Type} [Fintype A] {r : Room F q η γ} {P : Probes n F q}
    {U : Values n (A → Mass F q)} {g : Fin 2 → A → ℝ}
    (b : Beam r P U g)
    {J : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {a : List ℝ} {C β : ℝ} (hb : SpectrumBound r P J a C β)
    {R : Family → Jet ℂ n} (hc : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    {V I : Values n (Mass F q)} {p m : ℕ} (d : ℕ)

theorem scale_cubic (F : Network.Flow.Frame κ) (i j : ℕ) :
    (scale F (i+j)).val^3 = ((F.ratio.val^3)⁻¹)^j * (scale F i).val^3 := by
  rw [scale_add,mul_pow,scale_val,inv_pow,pow_right_comm,inv_pow]

def Total (b : Beam r P U g) : Prop := ∀ v : Values n (Mass F q),
  (∀ s : Sight F q n, s.observer b v = 0) → ∀ O, Remote F O → pair (P O) v = 0

include hb in
theorem shortened (hp : 0 < p) (m : ℕ) (s : Sight F q n) (I : Values n (Mass F q)) :
    Tendsto (fun i => (F.ratio.val^3)^(p*i) *
      s.sampleAt b m p (d+i) (J (p*i) I)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => p*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hp) tendsto_id
  have hu : Tendsto (fun i => d+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i d) tendsto_id
  have he := scan_fade (fun i => s.bound (r := r) m (d+i)) (P Placement.empty) s.dual
    ((remainder_limit hb I).comp ht) ((s.columns b hp).comp hu)
  refine he.congr fun i => ?_
  exact map_smul (s.sampleAt b m p (d+i)) _ _

include hb hr hc in
theorem cubic (hp : 0 < p) (h : Total b)
    (hu : ∀ (s : Sight F q n) v, Tendsto (fun i => s.sampleAt b m p i v)
      atTop (𝓝 (s.observer b v)))
    (ht : ∀ s : Sight F q n, Tendsto (fun i => (F.ratio.val^3)^(p*i) *
      s.sampleAt b m p (d+i) (shrinkJet r (p*i) I)) atTop
      (𝓝 (s.observer b ((scale F (p*d)).val^3 • V)))) :
    ∀ i O, Remote F O →
      pair (P O) (shrinkJet r i I - (scale F (p*d+i)).val^3 • V) =
        pair (P O) (J i I) := by
  have ha : Tendsto (fun i => d+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i d) tendsto_id
  have hk (s : Sight F q n) : kill a (fun i => s.observer b (shrinkJet r i I - J i I)) = 0 := by
    have hz := hb.annihilate I s.word (s.remote (r := r) b.placement) (s.adjusted b)
    simp only [Sight.observer,ContinuousLinearMap.coe_coe,Recovery.probe_apply]
    exact hz
  have he := identify_with_tail (g := fun s : Sight F q n => s.observer b)
    (f := fun s i => s.sampleAt b m p (d+i))
    (a := fun i => shrinkJet r i I) (b := fun i => J i I) (pow_pos F.ratio.property 3)
    hp hb.roots hk (fun s v => (hu s v).comp ha)
    (fun s => .of_forall fun i v hv => s.annihilate b hc hr m p (d+i) v (h v hv))
    _ ht (fun s => shortened b hb d hp m s I)
  intro i O hO
  rw [← sub_eq_zero,← pair_sub]
  refine h _ (fun s => ?_) O hO
  have hh := he s i
  change s.observer b (shrinkJet r i I) = _ + s.observer b (J i I) at hh
  rw [map_smul,smul_eq_mul] at hh
  rw [map_sub,map_sub,map_smul,smul_eq_mul,hh,scale_cubic,mul_assoc,add_sub_cancel_left,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
