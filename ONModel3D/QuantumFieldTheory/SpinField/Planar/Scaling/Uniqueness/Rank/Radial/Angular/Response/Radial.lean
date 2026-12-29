module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Insertion

/-! Cylinder units identify the alternating angular readings with the
radial operators, including the terms with a vacuum leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction hiding radius
open Stress.Geometry Stress.Insertion.Radial Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum emptyWord)
open Thermal.Dose.Neutral.Fourier (cosine)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}
    {q : Fin m → Bool} {u : Config 2 n} {z : Config 2 m}

theorem point_value (a : Sheet) : point K Δ a.q a.z = a.value K Δ :=
  (a.value_eq K Δ).symm

theorem point_empty (q : Fin 0 → Bool) (z : Config 2 0) :
    point K Δ q z = vacuum K Δ := by
  rw [point,Fin.prod_univ_zero,one_smul,vacuum,vector_eq_state]
  change cosine K Δ z q =
    state (magneticExtension K) Δ (Fin.elim0 : Spin.Color 0) (Fin.elim0 : Config 2 0)
  unfold cosine
  rw [Finset.sum_eq_single (Fin.elim0 : Spin.Color 0)]
  · rw [show z = Fin.elim0 from Subsingleton.elim _ _]
    simp [Thermal.Dose.Neutral.Fourier.product]
  · exact fun i _ hi => (hi (Subsingleton.elim _ _)).elim
  · exact fun hi => (hi (Finset.mem_univ _)).elim

theorem mode_empty (ξ : Lattice.Probe) (q : Fin 0 → Bool) (z : Config 2 0) :
    ξ.mode q z = 1 := by
  rw [show q = Fin.elim0 from Subsingleton.elim _ _,show z = Fin.elim0 from Subsingleton.elim _ _]
  exact Lattice.empty_read ξ

theorem point_conjugate (q : Fin m → Bool) (z : Config 2 m) :
    point K Δ (fun j => !(q j)) z = point K Δ q z := by
  rw [point,point,Lattice.cosine_negate]

theorem point_reindex (g : Geometry K Δ) (q : Fin m → Bool) (hz : Good z)
    (e : Fin n ≃ Fin m) : point K Δ (q ∘ e) (z ∘ e) = point K Δ q z := by
  rw [point,point,Initial.cosine_reindex g q hz e]
  congr 1
  exact Fintype.prod_equiv e _ _ fun _ => rfl

theorem blended_empty_left (g : Geometry K Δ) (p : Fin 0 → Bool) (u : Config 2 0)
    (hz : Good z) : blended K Δ p q (Fin.append u z) = point K Δ q z := by
  have he {T : Type} (v : Fin 0 → T) (x : Fin m → T) :
      Fin.append v x = x ∘ finCongr (Nat.zero_add m) := by
    funext j
    cases j using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j =>
      rw [Fin.append_right]
      apply congrArg x
      exact Fin.ext (by simp)
  rw [blended,he,he,he,point_reindex g q hz,point_reindex g (fun j => !(q j)) hz,
    point_conjugate,← two_smul ℝ,smul_smul]
  norm_num

theorem blended_empty_right (g : Geometry K Δ) (p : Fin n → Bool) (q : Fin 0 → Bool)
    (z : Config 2 0) (hu : Good u) : blended K Δ p q (Fin.append u z) = point K Δ p u := by
  have he {T : Type} (x : Fin n → T) (v : Fin 0 → T) :
      Fin.append x v = x ∘ finCongr (Nat.add_zero n) := by
    funext j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left]; rfl
    | right j => exact Fin.elim0 j
  rw [blended,he,he,he,point_reindex g p hu,← two_smul ℝ,smul_smul]
  norm_num

theorem alternate_empty (g : Geometry K Δ) (p p' : Fin 0 → Bool) (u : Config 2 0)
    (hz : Good z) :
    alternate K Δ p p' q u z = Double.wedge (vacuum K Δ) (point K Δ q z) := by
  rw [alternate,point_empty,point_empty,blended_empty_left g _ _ hz,blended_empty_left g _ _ hz,
    Double.wedge]

theorem point_flow (g : Geometry K Δ) (hs : UnitRadius s) (a : Sheet) :
    point K Δ a.q (s • a.z) = flow (magneticExtension K) Δ s (a.value K Δ) := by
  let T := Lattice.Track.fixed (1:ℝ) a Unit
  let b := (T.rescale zero_lt_one hs.1 hs.2).sheet ()
  change point K Δ b.q b.z = _
  rw [point_value]
  exact T.flow_value g zero_lt_one hs ()

theorem blended_insert (p : Profile K Δ) (h : Place s u) (b : Fin n → Bool) (hn : n ≤ 4)
    (a : Sheet) :
    blended K Δ b a.q (Fin.append u (s • a.z)) = p.insert s b hn u (a.value K Δ) := by
  rw [p.insert_eq b hn h,(p.action (h.slice b) hn).acts,← point_value,← point_value]
  rfl

theorem insert_vacuum (p : Profile K Δ) (h : Place s u) (b : Fin n → Bool) (hn : n ≤ 4) :
    p.insert s b hn u (vacuum K Δ) = point K Δ b u := by
  have he : Lattice.empty.value K Δ = vacuum K Δ := by
    rw [← point_value]
    exact point_empty Lattice.empty.q Lattice.empty.z
  rw [← he,← blended_insert p h b hn Lattice.empty]
  exact blended_empty_right p.geometry b _ _ h.good

theorem alternate_insert (p : Profile K Δ) (h : Place s u) (b b' : Fin n → Bool)
    (hn : n ≤ 4) (a : Sheet) :
    alternate K Δ b b' a.q u (s • a.z) =
      Double.both (p.insert s b hn u) (p.insert s b' hn u)
        (Double.wedge (vacuum K Δ) (a.value K Δ)) := by
  rw [alternate,blended_insert p h b hn,blended_insert p h b' hn,Double.wedge,
    map_smul,map_sub,Double.both_simple,Double.both_simple,
    insert_vacuum p h b hn,insert_vacuum p h b' hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
