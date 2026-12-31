module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Leg
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Local phases are determined by their readings and multiply under addition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Filter MeasureTheory Set
open Planar.Recovery.Plane (space project vacuum)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone planeNet_open planeNet_local)
open Fold (op)
open Tangent (symbol)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {G : Ground H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {U V : Motion H} {A B : H →L[ℂ] H} {F L : Field 2 → ℂ} {f : Field 2 → ℝ}
    {s t : ℝ}
local notation "𝓜" => planeNet G.net

open UniqueCFT.Geometry.Pulse (isOpen_develop bounded_develop)

variable {D E : Set ℂ} {x y : Lp ℝ 2 Q.toMeasure}

structure HasPhase (j : space Q →ₗᵢ[ℂ] H) (x : Lp ℝ 2 Q.toMeasure) (s : ℝ)
    (M : VonNeumannAlgebra H) (U : Motion H) : Prop where
  mem : op U ∈ M
  back : op U⁻¹ ∈ M
  acts : Acts j (symbol x s) (op U)
  inverse : Acts j (symbol x (-s)) (op U⁻¹)

def Screen (j : space Q →ₗᵢ[ℂ] H) (x : Lp ℝ 2 Q.toMeasure) (M : VonNeumannAlgebra H) : Prop :=
  ∀ s, ∃ U, HasPhase j x s M U

theorem separates (G : Ground H) {D : Set ℂ} (hb : Bornology.IsBounded D) :
    UniqueCFT.Modular.Cyclic (planeNet G.net D).commutant G.vacuum := by
  obtain ⟨R,hR⟩ := (bounded_develop (hb.subset (interior_subset (s := D)))).exists_norm_le
  refine Disk.far_cyclic G (isOpen_develop isOpen_interior) (R := R+1) ?_
  intro p hp
  have hh := hR p hp
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs] at hh
  exact ⟨(le_abs_self _).trans_lt (hh.1.trans_lt (lt_add_one _)),
    (le_abs_self _).trans_lt (hh.2.2.trans_lt (lt_add_one _))⟩

theorem HasPhase.unique (p : HasPhase j x s (𝓜 D) U) (q : HasPhase j x s (𝓜 E) V)
    (hΩ : j (Planar.Recovery.Plane.vacuum Q) = G.vacuum) (hd : Bornology.IsBounded D)
    (he : Bornology.IsBounded E) : U = V := by
  have h := Acts.unique (M := 𝓜 (D ∪ E)) (by rw [hΩ]; exact separates G (hd.union he))
    (planeNet_monotone _ subset_union_left p.mem) (planeNet_monotone _ subset_union_right q.mem)
    p.acts q.acts
  exact LinearIsometryEquiv.ext (fun z => DFunLike.congr_fun h z)

theorem HasPhase.mono (p : HasPhase j x s M U) (h : M ≤ N) : HasPhase j x s N U :=
  ⟨h p.mem,h p.back,p.acts,p.inverse⟩

theorem HasPhase.mul (p : HasPhase j x s M U) (q : HasPhase j y s M V) :
    HasPhase j (x+y) s M (U*V) := by
  refine ⟨M.mul_mem p.mem q.mem,?_,(p.acts.mul q.acts).congr ?_,?_⟩
  · rw [mul_inv_rev]
    exact M.mul_mem q.back p.back
  · filter_upwards [Lp.coeFn_add x y] with w hw
    simp only [symbol,hw,Pi.add_apply,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [mul_inv_rev]
  refine (q.inverse.mul p.inverse).congr ?_
  filter_upwards [Lp.coeFn_add x y] with w hw
  simp only [symbol,hw,Pi.add_apply,Complex.ofReal_add,mul_add,Complex.exp_add]
  exact mul_comm _ _

theorem Screen.add (p : Screen j x M) (q : Screen j y M) : Screen j (x+y) M := by
  intro s
  obtain ⟨U,hU⟩ := p s
  obtain ⟨V,hV⟩ := q s
  exact ⟨_,hU.mul hV⟩

theorem Screen.zero (j : space Q →ₗᵢ[ℂ] H) (M : VonNeumannAlgebra H) : Screen j 0 M := by
  intro s
  have h (s : ℝ) : Acts j (symbol (0 : Lp ℝ 2 Q.toMeasure) s) 1 := by
    refine (Acts.one j).congr ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 Q.toMeasure] with w hw
    simp [symbol]
  exact ⟨1,M.one_mem,by rw [inv_one]; exact M.one_mem,h s,by rw [inv_one]; exact h _⟩

theorem Screen.of_multiplier (h : UniqueCFT.Modular.Cyclic M.commutant (j (Planar.Recovery.Plane.vacuum Q)))
    (hp : ∀ s, Multiplier M j 1 (fun w => Real.cos (s*x w)) ∧
      Multiplier M j 1 (fun w => Real.sin (s*x w))) : Screen j x M := by
  intro s
  have he (w) : symbol x s w = Complex.exp (((s*x w : ℝ) : ℂ) * Complex.I) := by
    rw [symbol,Complex.ofReal_mul]
    congr 1
    ring
  obtain ⟨U,hU,hi,ha,hb⟩ := lift (F := symbol x s) h
    (by simpa only [he,Complex.exp_ofReal_mul_I_re] using (hp s).1)
    (by simpa only [he,Complex.exp_ofReal_mul_I_im] using (hp s).2) (Tangent.unit _ _)
  refine ⟨U,hU,hi,ha,hb.congr (.of_forall fun w => ?_)⟩
  simp [symbol,← Complex.exp_conj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
