module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Panel


/-! Construct the real radial renewal from a panel. Its laws
are the coefficientwise measurable tests, and its common null space
is exactly the kernel of all exterior jet readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open UniqueCFT.Rigidity.Arc (Jet)
open Power (diagonal shift pure)
open Module Finset
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ}


open Network
variable {Ω : Type} [MeasurableSpace Ω]


open Network.Flow
variable {ι κ V O : Type} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module (Jet ℂ n) V]
    {e : Basis ι ℝ (κ → (Jet ℂ n))} {a : Mark.Chain κ (Jet ℂ n) V} {q : (Jet ℂ n)} {w : Ω → ℝ}
    {arm sh : ℕ → N Ω →L[ℝ] N Ω}


namespace Panel

variable (P : Panel O e a q w arm sh)

def row (i : ι) :=
  rows P.detectors ((e.coord i).comp (a.D.restrictScalars ℝ))

def readings : Set ((Values n (N Ω)) →L[ℝ] ℝ) :=
  {L | ∃ o c, L = observe (P.table o) c}

omit [Fintype ι] in
theorem observation (o : O) (c : Dual ℝ (Jet ℂ n)) (z : Ω) (b : (Jet ℂ n)) :
    Nonempty (Observation e a P.row P.column (fun k => graded q (k+1) (arm k))
      (fun k => graded q k (sh k)) (observe (P.table o) c) (atom w (b,z))) := by
  refine ⟨b • P.state z,P.view o,c,fun k => ?_,fun k => ?_,fun i k => ?_,fun i k => ?_⟩
  · rw [observe_eq,graded_atom,P.raw,Mark.Chain.read,Mark.Chain.read,map_smul,
      map_smul,smul_eq_mul]
  · rw [observe_eq,graded_atom,P.mark,map_smul,map_smul,smul_eq_mul]
  · rw [row,rows_eq,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
      Mark.Chain.signal,Mark.Chain.row,map_smul,map_smul]
    refine congrArg (e.coord i) (congrArg a.D (funext fun j => ?_))
    rw [graded_atom,P.high,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [observe_eq,P.low]

omit [Fintype ι] [Fintype κ] in
theorem zero (x : (Values n (N Ω))) :
    (∀ L ∈ P.readings, L x = 0) ↔ ∀ o, Local.read x (P.table o) = 0 := by
  constructor
  · intro hx o
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun c => ?_
    rw [← observe_eq]
    exact hx _ ⟨o,c,rfl⟩
  rintro hx _ ⟨o,c,rfl⟩
  rw [observe_eq,hx,map_zero]

omit [Fintype ι] in
theorem valid :
    Constructor e a P.row P.column (fun k => graded q (k+1) (arm k))
      (fun k => graded q k (sh k)) (atom w) (tests Ω n) P.readings := by
  refine ⟨P.fast,separates P.weight,?_,fun _ => rows_test _ _,?_,?_,?_,?_⟩
  · rintro _ ⟨o,c,rfl⟩
    exact observe_test _ _
  · intro i x hx
    rw [row,rows_eq,show (fun j => Local.read x (P.detectors j)) = 0 from
      funext (P.null x ((P.zero x).mp hx)),map_zero]
  · exact fun L hL k => test_graded _ (P.pull_arm k) _ _ L hL
  · exact fun L hL k => test_graded _ (P.pull_shrink k) _ _ L hL
  rintro _ ⟨o,c,rfl⟩ ⟨b,z⟩
  exact P.observation o c z b

def operator := P.valid.operator

theorem free (x : (Values n (N Ω))) :
    x ∈ P.operator.free ↔ ∀ o, Local.read x (P.table o) = 0 := by
  rw [← P.zero]
  change (x ∈ ⨅ L : ↥P.readings, L.val.ker) ↔ _
  rw [Submodule.mem_iInf]
  constructor
  · exact fun h L hL => h ⟨L,hL⟩
  exact fun h L => h L.val L.property

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
