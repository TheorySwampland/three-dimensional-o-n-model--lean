module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The number of changed old gates is fixed before the late window. Arbitrary accuracy then remains available on the true table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)


variable [Nonempty A] {l : Filter ℕ} {N : ℕ → ℕ}

set_option maxHeartbeats 2800000 in
theorem result_with (hstrip : Strip.Estimates l N K U) (hb : Survey.Broad l N U)
    (hbase : ∀ s n, Baseline U s n) (g : ℕ) (mark : Fin 2 → A → ℝ) :
    Window_with l N U K g mark hbase := by
  intro k P D C H
  let B := max (2*Layout.budget m 1) (Density.Replacement.budget m C)
  have hB : 2*Layout.budget m 1 ≤ B := le_max_left ..
  obtain ⟨A₀,_,d₀,h₀⟩ := hb k ((k+1)*(2*(2^P*144))) B
  obtain ⟨A₁,_,h₁⟩ := Condition.uniform hstrip hb B k
  let R := max (max 1 A₀) H
  have hr : 1 ≤ R := (le_max_left ..).trans (le_max_left ..)
  have hA : A₀ ≤ R := (le_max_right ..).trans (le_max_left ..)
  let Z := max (max A₁ ((D:ℝ)+1)) (((4*P+1:ℕ):ℝ)*R)
  have hZ : A₁ ≤ Z := (le_max_left ..).trans (le_max_left ..)
  have hD : (D:ℝ)+1 ≤ Z := (le_max_right ..).trans (le_max_left ..)
  have hZ' : ((4*P+1:ℕ):ℝ)*R ≤ Z := le_max_right ..
  obtain ⟨d₁,h₁⟩ := (later_iff (l := l) (T := N)
    (f := fun s j => ∀ hx : Baseline U s (-(j:ℤ)), ∀ x, ‖x‖ ≤ 1 →
      ∀ S ⊆ box (Probe.size B j), Condition.Rule (TreeJet.table hx S x) K B j k (exp (Z*j)))).mp
    (h₁ Z hZ)
  obtain ⟨d₂,h₂⟩ := eventually_atTop.mp ((Leaf.absorb one_pos (k+1:ℝ)).and
    (Leaf.absorb one_pos (P:ℝ)))
  refine ⟨d₀+d₁+d₂,?_⟩
  filter_upwards [h₀,h₁] with s h₀ h₁ j hj x hx S h₀' Q J hj₀ hJ v hr' h hu c T₀ E hE O ho hl
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
  obtain ⟨hk,hP⟩ := h₂ j (by omega)
  have hn := Nat.cast_nonneg (α := ℝ) j
  have hs : S ⊆ box (Probe.size B j) := (Density.Replacement.domain m C j).trans
    (Critical.Cut.box_subset (Nat.ceil_mono (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) hn))))
  have hq := h₁ j (mem_Icc.mpr ⟨by omega,hhi⟩) h₀' x hx S hs
  have hm : Mass Q k P (exp (R*j)) := by
    intro I _ T
    dsimp only [Q]
    rw [table_price]
    exact (h₀ j (mem_Icc.mpr ⟨by omega,hhi⟩) x hx S hs T.prob T.privateLaw).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA hn))
  have h₃ : exp (R*j)^(4*P+1) ≤ exp (Z*j) := by
    rw [← Real.exp_natCast_mul,← mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hZ' hn)
  let f := fun i : Index v => Density.Graph.Measure.pinned K g mark h₀' S x c T₀ (v.get i)
  have hf (i : Index v) :
      f i = signal h mark U s j x i ∨ f i = Middle.leg K g mark h₀' S x c (v.get i) := by
    by_cases hi : v.get i ∈ T₀
    · exact .inl (Density.Graph.Measure.pinned_of_mem K g mark h₀' S x c hi (site h i))
    exact .inr (Density.Graph.Measure.pinned_of_notMem K g mark h₀' S x c hi)
  refine (array (hb := h₀') (c := c) hj₀ hJ hr' h hq hB hs
    (hk.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr hn)))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) hn))
    h₃ hu hm f hf E hE O ho hl).trans ?_
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hE).trans hP)
    (by positivity : 0 ≤ (exp (Z*j))⁻¹)).trans ?_
  rw [← Real.exp_neg,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hD hn]

theorem result (hstrip : Strip.Estimates l N K U) (hb : Survey.Broad l N U)
    (hbase : ∀ s n, Baseline U s n) (g : ℕ) (mark : Fin 2 → A → ℝ) :
    Window l N U K g mark hbase := by
  intro k P D C H
  obtain ⟨d,hd⟩ := result_with hstrip hb hbase g mark k P D C H
  refine ⟨d,?_⟩
  filter_upwards [hd] with s hs j hj x hx _ _ _ J hJ hJ' v hr h hu c
  simpa only [Density.Graph.Measure.pinned_empty] using hs j hj x hx J hJ hJ' v hr h hu c ∅

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite
end
