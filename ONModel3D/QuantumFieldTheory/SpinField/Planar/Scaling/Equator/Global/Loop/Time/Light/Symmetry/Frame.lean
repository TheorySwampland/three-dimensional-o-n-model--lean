module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Frame.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Choice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Conditional
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Selecting a local trial from finitely many interior tests -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Filter
open scoped InnerProductSpace
open Lower.Contact (openSquare openSquare_open)
open UniqueCFT.Geometry.Wedge (Motion mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti join le_meet)

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}

/-- Choose a single distant conditional vector on which both transported
sets of local readings have local approximants, retaining the frame displacement. -/
theorem trial (h : Ambient Ω M) (m : Magnetic Ω M j D) (f : Frames Ω M j D)
    (x : H) (hx : x ∉ Set.range j) :
    ∃ (A : H →L[ℂ] H) (δ : ℝ), Local M A ∧ 0 < δ ∧ 4*‖x-A Ω‖^2 < δ ∧
      ∀ (S : Finset (Test M)) (R ε : ℝ), 0 < ε → ∃ t : Trial Ω M D A δ,
        R ≤ t.r ∧
        (∀ Z ∈ M (openSquare 0 R), ‖⟪t.ξ,Z t.ξ⟫_ℂ-⟪Ω,Z Ω⟫_ℂ‖ ≤ ε*‖Z‖) ∧
        ∀ s ∈ S,
          (∃ B ∈ M s.window, ‖B‖ ≤ ‖s.op‖+1 ∧ ‖t.u (s.op t.ξ)-B t.ξ‖ ≤ ε) ∧
          (∃ B ∈ M s.window, ‖B‖ ≤ ‖s.op‖+1 ∧ ‖t.u.symm (s.op t.ξ)-B t.ξ‖ ≤ ε) := by
  obtain ⟨A,δ,hA,hδ,hd,hm⟩ := trial_reading h f x hx
  refine ⟨A,δ,⟨_,openSquare_open 0 1,square_bounded 0 1,hA⟩,hδ,hd,?_⟩
  intro S R ε hε
  classical
  let J := {s : Test M // s ∈ S} × Bool
  let Q := max 1 R
  let L := 2*‖A‖
  obtain ⟨c,hc,hchoose⟩ := choose_record (H := H) J hδ hε
    (show 0 ≤ L by dsimp only [L]; positivity)
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_left _ _)
  have hWin : ∀ᶠ r : ℝ in atTop, ∀ s ∈ S, closure s.window ⊆ openSquare 0 r :=
    (eventually_all_finset S).mpr fun s _ => eventually_square s.bounded.closure
  have hcond := conditional h (openSquare_open 0 Q) (square_nonempty 0 hQ) (square_bounded 0 Q) hc
  obtain ⟨r,hr,hWin,hcond⟩ := ((eventually_gt_atTop Q).and (hWin.and hcond)).exists
  obtain ⟨u,hu,huΩ,huF,huB,hmove⟩ := hm r (hQ.trans hr)
  let T := remote M D r
  have hTD : T ≤ D := (le_meet.mp (show T ≤ remote M D r from le_rfl)).1
  have hTr : T ≤ (M (openSquare 0 r)).commutant :=
    (le_meet.mp (show T ≤ remote M D r from le_rfl)).2
  have hD : D ≤ T.commutant := by
    rw [← m.masa]
    exact anti hTD
  have hT : T ≤ T.commutant := hTD.trans hD
  have hin {C : Set ℂ} (hC : C ⊆ openSquare 0 r) : M C ≤ T.commutant := by
    intro X hX
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro Y hY
    exact (VonNeumannAlgebra.mem_commutant_iff.mp (hTr hY) X (h.generated.mono hC hX)).symm
  let U := u.toLinearIsometry.toContinuousLinearMap
  let Y := U*A-A
  have hUT : U ∈ T.commutant := hD hu
  have hAT : A ∈ T.commutant := (hin (square_included 0 ((le_max_left 1 R).trans_lt hr))) hA
  have hY : Y ∈ T.commutant := sub_mem (mul_mem hUT hAT) hAT
  have hYn : ‖Y‖ ≤ L := calc
    _ ≤ ‖U*A‖+‖A‖ := norm_sub_le _ _
    _ ≤ ‖U‖*‖A‖+‖A‖ := add_le_add (norm_mul_le _ _) le_rfl
    _ ≤ L := by
      have he := mul_le_mul_of_nonneg_right u.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg A)
      dsimp only [L]
      linarith only [he]
  let V (k : J) : Motion H := if k.2 then u⁻¹ else u
  let X (k : J) := (V k).conjStarAlgEquiv k.1.val.op
  let P (k : J) := M k.1.val.window
  have hP (k : J) : P k ≤ T.commutant := hin (Set.Subset.trans subset_closure (hWin _ k.1.property))
  have hX (k : J) : X k ∈ join (P k) T := by
    have hv : Inside M D r (V k) := by
      cases hb : k.2
      · simpa [V,hb] using huF
      · simpa [V,hb] using huB
    apply hv k.1.val.z k.1.val.a k.1.val.b k.1.val.pos k.1.val.margin (hWin _ k.1.property)
    exact mem_conjugate.mpr (by simpa only [X,StarAlgEquiv.symm_apply_apply] using k.1.val.mem)
  obtain ⟨ξ,hξ,hfix,hYξ,hstate,htests⟩ :=
    hchoose Ω T (M (openSquare 0 Q)) h.norm hT (hcond T hTr) P X hP hX Y hY hYn hmove
  have huξ : u ξ = ξ := hfix U hUT huΩ
  have hlocal (s : Test M) (hs : s ∈ S) (b : Bool) :
      ∃ B ∈ M s.window, ‖B‖ ≤ ‖s.op‖+1 ∧ ‖V (⟨s,hs⟩,b) (s.op ξ)-B ξ‖ ≤ ε := by
    let k : J := (⟨s,hs⟩,b)
    obtain ⟨B,hB,hBn,hBe⟩ := htests k
    have hv : V k ξ = ξ := by
      cases b
      · exact huξ
      · exact u.symm_apply_eq.mpr huξ.symm
    have hv' : (V k).symm ξ = ξ := (V k).symm_apply_eq.mpr hv.symm
    exact ⟨B,hB,by simpa only [X,StarAlgEquiv.norm_map] using hBn,
      by simpa only [X,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hv'] using hBe⟩
  refine ⟨⟨r,u,ξ,hξ,hu,huΩ,huξ,huF,huB,hYξ⟩,(le_max_right _ _).trans hr.le,?_,?_⟩
  · intro Z hZ
    have hRQ : openSquare 0 R ⊆ openSquare 0 Q :=
      fun _ hz => ⟨hz.1.trans_le (le_max_right _ _),hz.2.trans_le (le_max_right _ _)⟩
    exact hstate Z (h.generated.mono hRQ hZ)
  · intro s hs
    exact ⟨hlocal s hs false,hlocal s hs true⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
