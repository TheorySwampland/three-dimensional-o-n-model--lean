module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Response

/-! Read a series of tests term by term. The sum may be known in the Hilbert space
only, once all weighted moments are absolutely summable. Readings of formal
inputs follow from those of real inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Meet.Reading.Orbit.Moment (size size_nonneg)
open Letter.Packet (Absolute)

/-- Only the coefficients in one finite jet enter an evaluated linear reading. -/
theorem box_expansion (J : Test →ₗ[R] R) (x : Test) :
    a.eval M (J x) = ∑ d ∈ Jet.box (Fin r) M,
      a.eval M (monomial d (1:ℝ)) * a.eval M (J (embed (term d x))) := by
  let D : Series (Fin r) (Dual ℝ (regular v.fixed)) := ofFn fun d =>
    { toFun := fun f => coeff d (J (embed f))
      map_add' := fun f g => by
        rw [show (embed (f+g) : Test) = embed f+embed g from Series.ext fun e => by
          rw [map_add,term_embed,term_embed,term_embed]; split <;> simp,map_add,map_add]
      map_smul' := fun c f => by
        rw [show (embed (c • f) : Test) = (C c : R) • embed f from Series.ext fun e => by
          rw [term_C,term_embed,term_embed]; split <;> simp,map_smul,smul_eq_mul,coeff_C_mul]
        rfl }
  have hJ : J = reading D := by
    apply scalar_ext
    intro f
    rw [Letter.Center.reading_embed]
    ext d
    rw [evaluate_coeff,term_ofFn]
    rfl
  let p : Test := ∑ d ∈ Jet.box (Fin r) M, (monomial d (1:ℝ) : R) • (embed (term d x) : Test)
  have hp (d) (hd : d ∈ Jet.box (Fin r) M) : term d (x-p) = 0 := by
    rw [map_sub,sub_eq_zero,map_sum,sum_eq_single_of_mem d hd]
    · rw [term_smul,sum_eq_single_of_mem (d,0) (by simp)]
      · rw [coeff_monomial_same,one_smul,term_embed,ite_eq_left rfl]
      · intro c hc hne
        rw [term_embed,ite_eq_right,smul_zero]
        intro h
        exact hne (Prod.ext (by simpa [h] using mem_antidiagonal.mp hc) h)
    · intro e he hne
      rw [term_smul]
      refine sum_eq_zero fun c hc => ?_
      by_cases h : c.2 = 0
      · have h' : c.1 = d := by simpa [h] using mem_antidiagonal.mp hc
        rw [h',coeff_monomial_ne hne.symm,zero_smul]
      · rw [term_embed,ite_eq_right h,smul_zero]
  have hz : a.eval M (J (x-p)) = 0 := by
    rw [UniqueCFT.Rigidity.Arc.read_box (a.eval M) (a.eval_tail M)]
    refine sum_eq_zero fun d hd => ?_
    have hq : coeff d (J (x-p)) = 0 := by
      rw [hJ,Letter.Center.reading,value_coeff]
      refine sum_eq_zero fun c hc => ?_
      rw [hp c.2 (Letter.Period.Mark.Slice.box_down hd
        (le_add_self.trans_eq (mem_antidiagonal.mp hc))),map_zero]
    rw [hq,map_zero,zero_mul]
  rw [map_sub,map_sub,sub_eq_zero] at hz
  rw [hz]
  simp only [p,map_sum,map_smul,smul_eq_mul,map_mul]

theorem extend_hasSum {I : Type*} {J : I → Test →ₗ[R] R} {K : Test →ₗ[R] R}
    (h : ∀ (L : Dual ℝ B) (f : regular v.fixed),
      HasSum (fun i => L (a.eval M (J i (embed f)))) (L (a.eval M (K (embed f)))))
    (L : Dual ℝ B) (x : Test) : HasSum (fun i => L (a.eval M (J i x))) (L (a.eval M (K x))) := by
  let H (d : Fin r →₀ ℕ) : Dual ℝ B := L.comp (LinearMap.mulLeft ℝ (a.eval M (monomial d (1:ℝ))))
  have hs := hasSum_sum (s := Jet.box (Fin r) M) fun d _ => h (H d) (term d x)
  simp only [box_expansion a M _ x,map_sum]
  exact hs

private theorem size_total {t : Site → regular v.fixed} {G : regular v.fixed}
    (h : HasSum (fun u => (t u).val) G.val)
    (hs : ∀ k p : ℕ, 2 ≤ p → Summable fun u => size v.fixed k p (t u).val)
    (k : ℕ) {p : ℕ} (hp : 2 ≤ p) : size v.fixed k p G.val ≤ ∑' u, size v.fixed k p (t u).val := by
  let e : ℕ ≃ Site := (nonempty_equiv_of_countable (α := ℕ) (β := Site)).some
  have ha : Absolute (fun n => t (e n)) := fun k p hp => (e.summable_iff.mpr (hs k p hp))
  have hG : ha.total = G := Subtype.ext (ha.sum.unique ((e.hasSum_iff (f := fun u => (t u).val)).mpr h))
  rw [← hG,← e.tsum_eq (fun u => size v.fixed k p (t u).val)]
  exact ha.size_le k p hp

private theorem finite_sum {W : Type*} [AddCommGroup W] [TopologicalSpace W] (F : Finset Site)
    (g : Site → W) : HasSum (fun u => if u ∈ F then g u else 0) (∑ u ∈ F, g u) := by
  have h : ∀ u ∉ F, (if u ∈ F then g u else 0) = 0 := fun u hu => ite_eq_right hu
  have h' := hasSum_sum_of_ne_finset_zero (L := .unconditional Site) h
  rwa [sum_congr rfl fun u hu => ite_eq_left hu] at h'

private theorem size_partial {t : Site → regular v.fixed} {G : regular v.fixed}
    (h : HasSum (fun u => (t u).val) G.val)
    (hs : ∀ k p : ℕ, 2 ≤ p → Summable fun u => size v.fixed k p (t u).val)
    (k : ℕ) {p : ℕ} (hp : 2 ≤ p) (F : Finset Site) :
    size v.fixed k p (G-∑ u ∈ F, t u).val ≤
      ∑' u, size v.fixed k p (t u).val - ∑ u ∈ F, size v.fixed k p (t u).val := by
  let t' (u : Site) := if u ∈ F then 0 else t u
  have hz (k p : ℕ) : size v.fixed k p (0 : regular v.fixed).val = 0 := Band.Path.size_zero v ..
  have ht (k p : ℕ) (u) : size v.fixed k p (t' u).val =
      size v.fixed k p (t u).val - if u ∈ F then size v.fixed k p (t u).val else 0 := by
    by_cases hu : u ∈ F
    · simp only [t',hu,ite_true,hz,sub_self]
    · simp only [t',hu,ite_false,sub_zero]
  have h' : HasSum (fun u => (t' u).val) (G-∑ u ∈ F, t u).val := by
    rw [Submodule.coe_sub,Submodule.coe_sum]
    refine (h.sub (finite_sum F fun u => (t u).val)).congr_fun fun u => ?_
    by_cases hu : u ∈ F
    · simp only [t',hu,ite_true,sub_self,Submodule.coe_zero]
    · simp only [t',hu,ite_false,sub_zero]
  have hs' (k p : ℕ) (hp : 2 ≤ p) := (hs k p hp).hasSum.sub (finite_sum F fun u => size v.fixed k p (t u).val)
  refine (size_total h' (fun k p hp => ?_) k hp).trans_eq ?_
  · simp only [ht]
    exact (hs' k p hp).summable
  · simp only [ht]
    exact (hs' k p hp).tsum_eq

/-- Convergence in the Hilbert space together with summable moments suffices
for every evaluated reading of the law. -/
theorem read_hasSum {t : Site → Test} {Y : Test}
    (h : ∀ d, HasSum (fun u => (term d (t u)).val) (term d Y).val)
    (hs : ∀ d (k p : ℕ), 2 ≤ p → Summable fun u => size v.fixed k p (term d (t u)).val)
    (L : Dual ℝ B) : HasSum (fun u => L (a.eval M (reading s.dynamics.Q (t u))))
      (L (a.eval M (reading s.dynamics.Q Y))) := by
  obtain ⟨k,p,hp,C,hC,hb⟩ := Product.reading_amount a M L
  let E (F : Finset Site) := ∑ d ∈ Jet.box (Fin r) M,
    (∑' u, size v.fixed k p (term d (t u)).val - ∑ u ∈ F, size v.fixed k p (term d (t u)).val)
  have hE : Tendsto (fun F => C*E F) atTop (𝓝 0) := by
    have h₁ : Tendsto E atTop (𝓝 (∑ d ∈ Jet.box (Fin r) M, (0:ℝ))) :=
      tendsto_finsetSum _ fun d _ => by
        have h₂ := (hs d k p hp).hasSum.const_sub (∑' u, size v.fixed k p (term d (t u)).val)
        rwa [sub_self] at h₂
    rw [sum_const_zero] at h₁
    simpa only [mul_zero] using h₁.const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_) hE)
  rw [norm_sub_rev,← map_sum,← map_sum,← map_sum,← map_sub,← map_sub,← map_sub,Real.norm_eq_abs]
  refine (hb _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) hC)
  rw [map_sub,map_sum]
  exact size_partial (h d) (hs d) k hp F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
