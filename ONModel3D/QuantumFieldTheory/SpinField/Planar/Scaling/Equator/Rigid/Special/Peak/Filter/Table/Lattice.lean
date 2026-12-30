module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber

/-! For preparing a scalar one may forget the magnetic marking of the
cone. This supplies an auxiliary charge even when all states of the
original fiber are magnetic. The physical rows remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output output_propagate)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel borel_wave transition transition_bound)
open Thermal.Exclusion.Detection.Positive (Board size)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {C : Frame P (u : Filter ℕ)} {S : Thermal.Exclusion.Delete.Exterior.Motion P}
    {N : ℕ → ℕ} {X : ℕ → Observable} {a b t U : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E → H} {x : H} {v o : P.E}

open Thermal.Dose.Transport.Physical (Heated fiber value value_lift value_positive value_norm
  lift exists_bottom Charge disc)
open Thermal.Exclusion.Detection.Positive.Disk (Lattice origin)
open Thermal.Exclusion.Detection.Positive.Disk.Cone (Realizes)

variable [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H}
    {D : VonNeumannAlgebra H} {Ω : H} {V : Set H} {Θ : Conjugation H} {m K : H →L[ℂ] H}

omit [CompleteSpace P.E] in
theorem Provides.transfer {Q : Fiber} {A : Frame Q (u : Filter ℕ)} {f : Q.E → H}
    (h : Provides C N b j M Ω V)
    (he : ∀ v, ∃ w, f w = j v ∧ ∀ n, A.lift n w = C.lift n v) : Provides A N b f M Ω V := by
  intro B hB hn hp
  obtain ⟨z,hz,X,hX,hv⟩ := h B hB hn hp
  obtain ⟨w,hw,hw'⟩ := he z
  refine ⟨w,hw.trans hz,X,hX,fun q hq => ?_⟩
  simpa only [hw'] using hv q hq

theorem unmarked (h : Heated M D V Θ K m) : Heated M D V Θ K 0 :=
  ⟨h.board,h.masa,h.closed,h.real,h.keeps,h.adjoint,h.compact,h.pos,
    zero_mem D,zero_mul _,map_zero _,Commute.zero_left _⟩

variable (h : Heated M D V Θ K 0) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))
local notation "F" => fiber h I hI
local notation "J₀" => value h I hI

theorem has_charge (hΩ : Ω ≠ 0) : Nonempty (F).Charge := by
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  have hone : (1 : H →L[ℂ] H) ≠ 0 := fun he => hΩ (DFunLike.congr_fun he Ω)
  obtain ⟨v,d,e,hv,_⟩ := exists_bottom B h.masa.ge h.keeps h.adjoint h.compact h.pos
    (one_mem D) (one_mul _) (by exact star_one _) (Commute.one_left _) hone
  exact ⟨(⟨v,⟨d,e,hv⟩,rfl⟩ : Charge D V K 0)⟩

theorem provides {A : Frame (fiber h I hI) (u : Filter ℕ)} {ω : (fiber h I hI).E}
    (hn : Tendsto N u atTop) (hb : 0 < b) (hΩ : Ω ≠ 0) (hω : J₀ ω = Ω)
    (ho : Realizes A (fun _ => origin) ω)
    (hc : ∀ χ : (F).Charge, ∀ B ∈ M (disc b), ∀ X : (F).E →L[ℝ] (F).E, ‖X‖ ≤ 1 →
      (∀ x ∈ (F).positive, X x ∈ (F).positive) →
      (∀ x, J₀ (X x) = B (J₀ x)) → ∃ t : Lattice u N b F χ, t.frame = A ∧ t.action = X) :
    Provides A N b J₀ M Ω V := by
  intro B hB hnorm hp
  obtain ⟨χ⟩ := has_charge h I hI hΩ
  let X := lift h I hI B (h.real_keeps hp)
  have he (x) : J₀ (X x) = B (J₀ x) := value_lift h I hI B _ x
  have ht : ‖X‖ ≤ 1 := by
    refine X.opNorm_le_bound zero_le_one fun x => ?_
    rw [← value_norm h I hI,he,← value_norm h I hI x]
    exact B.le_of_opNorm_le hnorm _
  have hpos (x) (hx : x ∈ (F).positive) : X x ∈ (F).positive := by
    rw [value_positive,he]
    exact hp _ ((value_positive h I hI x).mp hx)
  obtain ⟨t,ha,hX⟩ := hc χ B hB X ht hpos he
  refine ⟨t.action ω,?_,lattice hn hb t ha (by rwa [ha])⟩
  rw [hX,he,hω]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table
end
