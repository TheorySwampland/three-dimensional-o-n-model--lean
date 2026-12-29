module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Word

/-! # Splitting the velocity reading at finitely many punctures

The velocity is locally constant wherever the mask changes the
strain pairing. The signed outer and inner terms use the same
normalization at every marked site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment vector diff)
open Discrete.Cover (Layout box_le shift_plus shift_minus)
open Ward.Detector (point)
open Trace (Motion)
open Stress.Fixed.Construction.Displacement renaming step → axis

variable {n d r H m L M w : ℕ} {x : Fin n → Site} {y : Site}
open Ward

variable {ν : Mesh.Grid.Law} {U : Raw} {B : ℝ}
    {l : Fin n → Fin 2} {a : Spacing} {q : Motion}

private theorem pairing (hν : IsFreeBoundaryState betaChi ν)
    (hU : Mesh.Local ν U w B) (hs : ∀ ω, (U ω).IsSymm)
    (p : Layout d H M x) (hr : 3*r ≤ d) (hm : 1 ≤ m)
    (hw : 2*m+2 ≤ H/4) (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L)
    (hM : 4*L ≤ M) (v : Fin n → Point 2) (a : Spacing) (l : Fin n → Fin 2) :
    Stream.reading ν a U l x M (extension a H M r x v) =
      a.val^3 * ∑' y, mask L m x y * ∑ j, ∑ i, diff a i (flow H r x v j) y *
        moment ν l x (Discrete.tensor a U i j) y := by
  rw [Stream.reading,← tsum_mul_left,tsum_eq_sum (s := box M)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [extension,Stream.moment_strain hν hU hs _ _ _ _ hy]
    by_cases h : mask L m x y = 1
    · simp only [h,one_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have ha : 0 < a.val := a.property
      rw [Discrete.tensor,Discrete.moment_smul,Ward.correlation,flow]
      field_simp
    rw [← flow]
    simp only [flat_mask p hr hm hw hc hL v a h,zero_mul,Finset.sum_const_zero,mul_zero]
  intro y hy
  rw [mask_far p hm hw hc hL (fun hz => hy (box_le (by omega : 2*L ≤ M) hz)),
    zero_mul,mul_zero]

theorem split (hν : IsFreeBoundaryState betaChi ν)
    (hU : Mesh.Local ν U w B) (hs : ∀ ω, (U ω).IsSymm)
    (p : Layout d H M x) (hr : 3*r ≤ d) (hm : 1 ≤ m)
    (hw : 2*m+2 ≤ H/4) (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L)
    (hM : 4*L ≤ M) (q : Motion) (a : Spacing) (l : Fin n → Fin 2) :
    Special.reading ν q a U H M r l x =
      bulk ν q a U l x L m H r + exterior ν q a U l x L - interior ν q a U l x m := by
  let v := flow H r x (marks q a x)
  have hf := mask_finite p hm hw hc hL
  have hc₀ :
      (∑' y, mask L m x y * ∑ j, ∑ i, diff a i (v j) y * moment ν l x (Discrete.tensor a U i j) y) =
        (∑' y, ∑ j, mask L m x y * Discrete.radial a (adjusted q a v) j y *
          moment ν l x (vector a U j) y) +
        ∑' y, charge ν a U l x (mask L m x) (adjusted q a v) y := by
    cases q with
    | dilation => exact Discrete.cutoff a _ v _ _ hν hU hf
    | special => exact Special.cutoff a _ v _ _ hν hU hs hf
  rw [Special.reading,pairing hν hU hs p hr hm hw hc hL hM,hc₀,mul_add,add_sub_assoc]
  conv_lhs => rhs; rw [← tsum_mul_left]
  refine congrArg₂ (· + ·) ?_ (edge_sum ν a U l q p hr hm hw hc hL).tsum_eq
  rw [bulk,tsum_eq_sum (s := box (2*L))]
  · simp only [radial_adjusted,v]
  intro y hy
  simp [mask_far p hm hw hc hL hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
