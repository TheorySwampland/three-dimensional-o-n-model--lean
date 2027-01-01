module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Widen

/-! Enlarging the allowed local support preserves both the grid and its exterior display. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

variable {Q : Probes n F v}
    (p : Full.Chart η P R) (g₀ : Full.Chart η Q R) (h : v ≤ u)

include p g₀ in
theorem enlarge_pair (O : Family) (w : Values n (Mass F v)) :
    pair (P O) (fun j => widen h η (w j)) = pair (Q O) w := by
  let T := fun j => (P O j).comp (widen h η)
  have ht (j : Index n) : T j ∈ Full.tests F v := by
    obtain ⟨L,hL⟩ := (show Initial.Tested (P O j) from p.normal O j)
    obtain ⟨V,hV⟩ := reprice_tested h (le_refl η.val) L
    exact ⟨V,fun M => (hL _).trans (hV M)⟩
  have he : Full.testAt T = Full.testAt (Q O) := by
    refine (Full.normal_test ht).ext (Full.normal_test (g₀.normal O)) (Full.points F v η)
      (fun z => ?_)
    change Full.testAt (P O) (widen h η (point η z)) = _
    rw [widen_point,p.point_eq,g₀.point_eq]
    rfl
  rw [Full.pair_sum,Full.pair_sum]
  exact sum_congr rfl fun j _ => congrArg (· * basis n j) (congrFun he (w j))

include h in
theorem enlarge_grid (C : Layout F q v X.card) (hc : OnGrid X C e) :
    ∃ A : Layout F q u X.card, OnGrid X A e ∧ C.center = A.center ∧ C.scale = A.scale :=
  ⟨{ C with inside := fun i => (C.inside i).trans h },⟨hc.center,hc.scale⟩,rfl,rfl⟩

include p g₀ in
theorem Displays.enlarge {w : Values n (Mass F v)} (hw : Displays η hA hq U Q e X f w) :
    Displays η hA hq U P e X f (fun j => widen h η (w j)) := by
  obtain ⟨B,a,hb,ha,he⟩ := hw
  obtain ⟨A,hc,h₁,h₂⟩ := enlarge_grid h B hb
  have hy : panel η hA hq U A a = fun i => widen h η (panel η hA hq U B a i) := by
    funext i
    simp only [panel,vector,multiply,map_sum,map_smul,widen_product h η hA B A h₁ h₂ hq]
  refine ⟨A,a,hc,ha,?_⟩
  rw [mem_kernel]
  intro O ho
  have ht : Exterior F v O := by
    refine ⟨ho.valid,fun i => ?_⟩
    rcases ho.outside i with hi|hi
    · exact Or.inl ((add_le_add h le_rfl).trans hi)
    exact Or.inr ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))).trans hi)
  rw [pair_sub,sub_eq_zero,hy,enlarge_pair p g₀ h,enlarge_pair p g₀ h]
  exact equal_tests he ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
