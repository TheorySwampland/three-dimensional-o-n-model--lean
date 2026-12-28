module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Trace

/-! The span over a formal base of finitely many vectors on the sheets
is closed for finite jet readings. The projections use arbitrary lines
in the parameter space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

open MvPowerSeries Selection.Terminal Selection.Valuation Selection.Branch
open UniqueCFT.Rigidity.Arc (Jet linear_compact)
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β γ κ σ : Type} [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ]

def cut (N : ℕ) (x : Formal ι) : Formal ι :=
  ∑ d ∈ Jet.box ι N, monomial d (coeff d x)

theorem cut_conv (N : ℕ) (x : Formal ι) : Conv (cut N x) :=
  Conv.sum _ fun d _ => Conv.monomial d _

theorem read_cut {n N : ℕ} (hn : n ≤ N) (x : Formal ι)
    (φ : Formal ι →ₐ[ℂ] Jet ℂ n) (hφ : IsLocalHom φ) : φ (cut N x) = φ x := by
  classical
  rw [← sub_eq_zero,← map_sub]
  apply Jet.finite_reading φ hφ
  intro d hd
  have h : d ∈ Jet.box ι N := Finset.mem_Iic.mpr fun i =>
    (show d i ≤ n from Finset.mem_Iic.mp hd i).trans hn
  rw [cut,map_sub,map_sum,Finset.sum_eq_single_of_mem d h,coeff_monomial_same,sub_self]
  exact fun l _ hl => coeff_monomial_ne hl.symm _

private def coordinate (i : σ) : (σ × (β →₀ ℕ) → ℂ) →ₗ[ℂ] Formal β where
  toFun x d := x (i,d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def readLine (n : ℕ) (z : γ → ℂ) : Formal γ →ₐ[ℂ] Jet ℂ n :=
  (readJet n).comp (line z)

private theorem readLine_local (n : ℕ) (z : γ → ℂ) : IsLocalHom (readLine n z) := by
  have ha := line_local z
  have hb := readJet_local n
  exact ⟨fun x hx => isUnit_of_map_unit (line z) x (isUnit_of_map_unit (readJet n) _ hx)⟩

theorem closed (A : κ → Formal ι →ₐ[ℂ] Formal γ) (v : Formal β →ₐ[ℂ] Formal γ)
    (hl : ∀ k, IsLocalHom (A k)) (hv : IsLocalHom v) (b : σ → Formal ι) (x : Formal ι)
    (hx : ∀ n, ∃ c : σ → Formal β, ∀ k, A k (cut n x) = ∑ j, v (c j) * A k (b j)) :
    ∃ c : σ → Formal β, ∀ k, A k x = ∑ j, v (c j) * A k (b j) := by
  let J := ℕ × κ × (γ → ℂ)
  let I := σ × (β →₀ ℕ)
  let B (k : κ) : (I → ℂ) →ₗ[ℂ] Formal γ :=
    ∑ i, (LinearMap.mulRight ℂ (A k (b i))).comp (v.toLinearMap.comp (coordinate i))
  have hB (k : κ) (p : I → ℂ) : B k p = ∑ i, v (coordinate i p) * A k (b i) := by
    rw [show B k = ∑ i, (LinearMap.mulRight ℂ (A k (b i))).comp
      (v.toLinearMap.comp (coordinate i)) from rfl,LinearMap.sum_apply]
    rfl
  let L (j : J) : (I → ℂ) →ₗ[ℂ] Jet ℂ j.1 :=
    (readLine j.1 j.2.2).toLinearMap.comp (B j.2.1)
  let u (j : J) : Jet ℂ j.1 := readLine j.1 j.2.2 (A j.2.1 x)
  have hs (j : J) : ∃ t : Finset I, ∀ p : I → ℂ, (∀ i ∈ t, p i = 0) → L j p = 0 := by
    refine ⟨Finset.univ ×ˢ Jet.box β j.1,fun p hp => ?_⟩
    let f := readLine j.1 j.2.2
    have hf : IsLocalHom f := readLine_local _ _
    have hz (i : σ) : f (v (coordinate i p)) = 0 :=
      Jet.finite_reading (f.comp v)
        ⟨fun q hq => isUnit_of_map_unit v q (isUnit_of_map_unit f _ hq)⟩ _
        (fun d hd => hp (i,d) (Finset.mem_product.mpr ⟨Finset.mem_univ _,hd⟩))
    change f (B j.2.1 p) = 0
    rw [hB,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul,hz,zero_mul]
  have ht (s : Finset J) : ∃ p : I → ℂ, ∀ j ∈ s, L j p = u j := by
    obtain ⟨c,hc⟩ := hx (s.sup Prod.fst)
    let p (i : I) := coeff i.2 (c i.1)
    refine ⟨p,fun j hj => ?_⟩
    let f := readLine j.1 j.2.2
    have hf : IsLocalHom f := readLine_local _ _
    have ha := hl j.2.1
    change f (B j.2.1 p) = f (A j.2.1 x)
    rw [hB]
    change f (∑ i, v (c i) * A j.2.1 (b i)) = _
    rw [← hc]
    exact read_cut (Finset.le_sup (f := Prod.fst) hj) x (f.comp (A j.2.1))
      ⟨fun q hq => isUnit_of_map_unit (A j.2.1) q (isUnit_of_map_unit f _ hq)⟩
  obtain ⟨p,hp⟩ := linear_compact (J := J) (V := fun j => Jet ℂ j.1) L u hs ht
  refine ⟨fun i => coordinate i p,fun k => line_ext fun z => Probe.reduction_ext fun n => ?_⟩
  rw [← hB]
  exact (hp (n,k,z)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
