module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Uniform
import Mathlib.Tactic.Positivity

/-! A bounded sequence of inputs gives an absolutely convergent
series of regular symmetric tests. Its value has every finite moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {h : ∀ S x, 0 < entries q S x}
    {I : Type} [Fintype I] {X : ℕ → Hilbert q} {d : ℝ}


def SeriesBounds (h : ∀ S x, 0 < entries q S x) (X : ℕ → Hilbert q) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D : ℕ → ℝ, Summable D ∧
    ∀ n, Decays q (2*k) d (D n) (canon h (X n))

def ColumnBounds (h : ∀ S x, 0 < entries q S x) (L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D : ℕ → ℝ, Summable D ∧
    ∀ n x, Decays q (2*k) d (D n) (canon h (L n (Pi.single x 1)))

theorem SeriesBounds.summable (hX : SeriesBounds h X) : Summable X := by
  obtain ⟨_,hd,_,hD,hf⟩ := hX 1 one_pos
  exact series_summable h le_rfl hd hD hf

variable {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q}

theorem ColumnBounds.operator (hL : ColumnBounds h L) (k : ℕ) (hk : 0 < k) :
    ∃ d > (0:ℝ), ∃ D : ℕ → ℝ, Summable D ∧ (∀ n, 0 ≤ D n) ∧ ∀ n (x : I → ℝ),
      Decays q (2*k) d (D n * ‖x‖) (canon h (L n x)) := by
  obtain ⟨d,hd,F,hF,hf⟩ := hL k hk
  let D (n) := (Fintype.card I : ℝ)*|F n|
  have hD : Summable D := hF.abs.mul_left _
  refine ⟨d,hd,D,hD,fun n => by unfold D; positivity,?_⟩
  intro n x
  rw [span_basis (L n) x]
  let V (j) := x j • L n (Pi.single j 1)
  have hV (j) : Decays q (2*k) d (|x j| * F n) (canon h (V j)) := by
    change Decays _ _ _ _ (coefficients h (x j • _))
    rw [map_smul]
    exact (hf n j).scale _
  refine (finite_decays h univ (show 1 ≤ 2*k by omega) (fun j _ => hV j)).mono le_rfl le_rfl ?_
  calc
    _ ≤ ∑ _j : I, |F n| * ‖x‖ := sum_le_sum fun j _ => by
      rw [mul_comm |x j|]
      exact mul_le_mul (le_abs_self _) (norm_le_pi_norm x j) (abs_nonneg _) (abs_nonneg _)
    _ = D n*‖x‖ := by rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]

theorem ColumnBounds.series (hL : ColumnBounds h L) (w : ℕ → (I → ℝ))
    (hw : ∃ B : ℝ, ∀ l, ‖w l‖ ≤ B) : SeriesBounds h fun l => L l (w l) := by
  obtain ⟨B,hB⟩ := hw
  intro k hk
  obtain ⟨d,hd,D,hD,hD₀,hf⟩ := hL.operator k hk
  exact ⟨d,hd,_,hD.mul_right B,fun n =>
    (hf n (w n)).mono le_rfl le_rfl (mul_le_mul_of_nonneg_left (hB n) (hD₀ n))⟩

variable [Nonempty A] {Q : FieldLaw 2} {m : ℕ} {Δ : ℝ} (v : Model Q Δ m A)

def symmetricSubspace : Submodule ℝ (Hilbert v.q) :=
  (v.U.Sym v.fixed).map (regular v.fixed).subtype

theorem series_regular {X : ℕ → Hilbert v.q} (hX : SeriesBounds (model_positive v) X) :
    (∑' n, X n) ∈ regular v.fixed := by
  choose! d hd D hD hf using hX
  exact regular_budget v (d := d) (D := fun k => ∑' n, D k n)
    fun k hk => ⟨hd k hk,series_decays _ hk (hd k hk) (hD k hk) (hf k hk)⟩

theorem series_symmetric {X : ℕ → Hilbert v.q} (hX : SeriesBounds (model_positive v) X)
    (hs : ∀ n, X n ∈ symmetricSubspace v) : (∑' n, X n) ∈ symmetricSubspace v := by
  have he (n) : v.U.projection v.fixed (X n) = X n := by
    obtain ⟨y,hy,he⟩ := hs n
    change y.val = X n at he
    rw [← he]
    rw [← v.U.lift v.estimates y,v.U.project_of_mem v.estimates y hy]
  have ht := (v.U.projection v.fixed).hasSum hX.summable.hasSum
  simp only [he] at ht
  let x : regular v.fixed := ⟨_,series_regular v hX⟩
  have hp : v.U.projection v.fixed x.val = x.val := by
    rw [show x.val = ∑' n, X n from rfl]
    exact ht.unique hX.summable.hasSum
  exact ⟨_,(v.U.C v.estimates x).property,(v.U.lift v.estimates x).trans hp⟩

local notation "P" => Carrier.advance v.homogeneous (model_positive v) v.fixed

theorem advance_symmetric {x : Hilbert v.q} (hx : x ∈ symmetricSubspace v) :
    P x ∈ symmetricSubspace v := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,v.U.advance_mem v.estimates v.homogeneous ⟨y,hy⟩,
    (stationary_step v.homogeneous (model_positive v) v.estimates y).symm⟩

omit [Fintype I] in
theorem kernel_symmetric {U : (I → ℝ) →ₗ[ℝ] Hilbert v.q} (hu : ∀ x, U x ∈ symmetricSubspace v)
    (M : ℕ → (I → ℝ) →L[ℝ] (I → ℝ)) (l : ℕ) (x : (I → ℝ)) :
    stationaryKernel P U M l x ∈ symmetricSubspace v := by
  induction l with
  | zero => exact advance_symmetric v (hu _)
  | succ l ih => exact advance_symmetric v ((symmetricSubspace v).sub_mem ih (hu _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
