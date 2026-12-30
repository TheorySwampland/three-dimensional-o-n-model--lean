module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Period
import Mathlib.Tactic.Ring

/-! Uniform finite thermal cancellation on integer layouts implies the physical filter estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Filter UniqueCFT.Entropy
open Equator.Loop.Time Equator.Loop.Time.Lower
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row)
open Light.Slab (Cancellation)
open Light.Slab.Word (limits)
open Light.Slab.Angular (sectionAt edgeNeighbourhood matrixPeriod)
open Light.Frequency (displacedSample)
open Surface.Plane (Whole step)
open Surface.Plane.Edge (digit)
open Lower.Duality (trial location)
open Lower.Average.Defect (Layout)
open scoped Matrix.Norms.L2Operator

def FiniteEstimate : Prop :=
  ∀ H : ℕ, 0 < H → ∃ J : ℕ, 0 < J ∧ ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∀ C : ℕ, 0 < C → ∃ M : ℕ,
      ∀ (β : Length.Band) {g : Layout} {s₀ m : ℕ} {r : ℝ} {B E : Finset Sweep.Site},
        g.Fits J K s₀ C M r m B E →
        ∀ s t : Finset Bit, s.image Prod.fst ⊆ B → t.image Prod.fst ⊆ E →
          ∀ᶠ j : ℕ in atTop,
            ∀ a c : ℕ+, g.d.val+a.val = 2*2^j*g.s.val →
              g.u.val+c.val = 2*2^j*g.s.val →
              Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(edgeNeighbourhood (s.image Prod.fst))) →
              Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(t.image Prod.fst)) →
              ∀ᶠ n : ℕ in atTop,
                ∀ (hs : ∀ x ∈ s, x.2 < n) (ht : ∀ x ∈ t, x.2 < n)
                  (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ),
                  ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
                  ∀ p : (ℤ → ℂ) →ₗ[ℂ] ℂ, Cancellation m H p →
                    let A := Strip.Flat.layer β n (g.d+a) (g.u+c)
                    ‖trial A (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) hs X)
                      (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) ht Y) p m g.L‖ ≤
                      ‖A‖^(4*g.L)*Real.exp (-(m:ℝ))

variable {s t : Finset Bit}

theorem transfer (g : Layout) (β : Length.Band)
    {m H L : ℕ} (hL : 100*m < g.L) (hL' : g.L ≤ L) (hd : Disjoint s t)
    (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ)
    {p : (ℤ → ℂ) →ₗ[ℂ] ℂ} (hp : Cancellation m H p)
    (h : ∀ᶠ j : ℕ in atTop,
      ∀ a c : ℕ+, g.d.val+a.val = 2*2^j*g.s.val → g.u.val+c.val = 2*2^j*g.s.val →
      Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(edgeNeighbourhood (s.image Prod.fst))) →
      Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(t.image Prod.fst)) →
      ∀ᶠ n : ℕ in atTop,
        ∀ (hs : ∀ x ∈ s, x.2 < n) (ht : ∀ x ∈ t, x.2 < n),
        let A := Strip.Flat.layer β n (g.d+a) (g.u+c)
        ‖trial A (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) hs X)
          (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) ht Y) p m g.L‖ ≤
          ‖A‖^(4*g.L)*Real.exp (-(m:ℝ))) (x y : Whole β) :
    ‖p (displacedSample (step β) (digit β s X) (digit β t Y) x y L)‖ ≤
      ‖x‖*(Real.exp (-(m:ℝ))*‖y‖) := by
  let P := Average.Defect.Period.run g
  apply Trial.trial_bound P β X Y hd hp (hL.trans_le hL') (Real.exp_pos _).le _ x y
  have hf : ∀ᶠ v in limits, ‖trial (Trial.K β P v) (P.present v X) (P.present v Y) p m g.L‖ ≤
      ‖Trial.K β P v‖^(4*g.L)*Real.exp (-(m:ℝ)) := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [h, Average.Defect.Period.eventually_size g, (Average.Defect.Period.run g).section_inj
      (edgeNeighbourhood (s.image Prod.fst)), (Average.Defect.Period.run g).section_inj (t.image Prod.fst)]
      with j hj ⟨hj₁,hj₂⟩ hi ho
    have hdigits (U : Finset Bit) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ U, z.2 < n :=
      (eventually_all_finset U).mpr fun z _ => eventually_gt_atTop _
    filter_upwards [hj _ _ hj₁ hj₂ hi ho, hdigits s, hdigits t] with n hn hs ht
    rw [P.present_eq (j,n) hs X, P.present_eq (j,n) ht Y]
    exact hn hs ht
  exact hf.mono fun v hv => Duality.trial_mono _ _ _ p hL hL' hv

open Lower.Average.Defect (eventually_layout unit_matrix scale_sample)

/-- Rectangular cancellation follows from the finite estimate on growing defect periods. -/
theorem FiniteEstimate.filter (bound : FiniteEstimate) : FilterEstimate := by
  intro a b δ hδ H hH
  obtain ⟨J,_,K,hK,bound⟩ := bound H hH
  obtain ⟨s₀,hs₀,layout⟩ := eventually_layout a b hδ J K hK
  refine ⟨s₀,hs₀,?_⟩
  filter_upwards [layout] with κ hk K₀ hK₀
  obtain ⟨C,hC,hlayout⟩ := hk
  obtain ⟨M,hbound⟩ := bound C hC
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hlayout M] with r hr β _ m L hmr hrm hL B E hB hE T S hT hS p hp x y
  obtain ⟨g,fit⟩ := hr m hmr hrm B E hB hE
  obtain ⟨d,X,hX,rfl⟩ := hT
  obtain ⟨e,Y,hY,rfl⟩ := hS
  obtain ⟨A,hA,rfl⟩ := unit_matrix hK₀ X hX
  obtain ⟨D,hD,rfl⟩ := unit_matrix hK₀ Y hY
  have hs : (block d B).image Prod.fst ⊆ B := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_block.mp hq).1
  have ht : (block e E).image Prod.fst ⊆ E := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_block.mp hq).1
  have hdis : Disjoint (block d B) (block e E) := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    have hz₀ := hB z.1 (mem_block.mp hz).1
    have he₀ := hE z.1 (mem_block.mp hz').1 (location r z.1) hz₀
    exact (not_le_of_gt hδ) (by simpa only [dist_self] using he₀)
  have hlocal := hbound β fit _ _ hs ht
  have htr := transfer g β fit.depth_room (fit.depth_bound.trans hL) hdis A D hp
    (hlocal.mono fun j hj a' c ha' hc hi ho =>
      (hj a' c ha' hc hi ho).mono fun n hn hs' ht' => hn hs' ht' A D hA hD p hp) x y
  rw [Surface.Plane.Edge.digit_smul,Surface.Plane.Edge.digit_smul,scale_sample,map_smul,norm_smul,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hK₀.le]
  refine (mul_le_mul_of_nonneg_left htr (mul_self_nonneg K₀)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
