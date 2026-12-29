module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Span.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Source
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Two real finite tables realize the magnetic coordinate frame. The same tables
transform in every model with the same action on the alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical hiding halfTurn
open Filter MeasureTheory Stress
open Letter.Packet.Field
open Letter.Packet.Field.Annulus.Symmetry
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Signed Group3)
open Stress.Fusion.Odd
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
  {Q Q' : FieldLaw 2} {Δ Δ' : ℝ} {m n : ℕ}

private def firstFlip : Group3 := (1,⟨1,fun i => decide (i = 0)⟩)

private def swap : Group3 := (1,⟨Equiv.swap 0 1,fun _ => false⟩)

private theorem half_commutes (g : Group3) : halfTurn * g = g * halfTurn := by
  refine Prod.ext ?_ (Signed.ext ?_ ?_)
  · change 1 * g.1 = g.1 * 1
    rw [one_mul,mul_one]
  · change 1 * g.2.perm = g.2.perm * 1
    rw [one_mul,mul_one]
  · intro i
    change (g.2.flip i ^^ true) = (true ^^ g.2.flip i)
    exact Bool.xor_comm _ _

private theorem action_magnet (v : Source Q Δ m A) (u : Internal) (i : Fin 2) :
    action v.system v.orthogonal (1,u) (Magnet.state (normalizedKernel Q) Δ i) =
      u.sign i • Magnet.state (normalizedKernel Q) Δ (u.perm i) := by
  let T := action v.system v.orthogonal (1,u)
  have hword : moved (1,u) (Magnet.leg i) = Magnet.leg (u.perm i) := by
    rw [moved,show ((1,u) : Group3).1 = 1 from rfl,map_one,
      Uniqueness.Rank.Radial.Cube.word_one]
    rfl
  have hbase : T (Magnet.base (normalizedKernel Q) Δ i) =
      u.sign i • Magnet.base (normalizedKernel Q) Δ (u.perm i) := by
    dsimp only [T,Magnet.base]
    rw [action_vector,hword]
    change (∏ _ : Fin 1, u.sign i) • _ = _
    rw [Fin.prod_univ_one]
  refine tendsto_nhds_unique ((T.continuous.tendsto _).comp (v.system.geometry.limit i))
    (((v.system.geometry.limit (u.perm i)).const_smul (u.sign i)).congr' ?_)
  filter_upwards [Layer.eventually_unit] with t ht
  change u.sign i • Magnet.approach (normalizedKernel Q) Δ (u.perm i) t =
    T (Magnet.approach (normalizedKernel Q) Δ i t)
  simp only [Magnet.approach,Layer.normalized,smul_apply,map_smul]
  rw [show T (Stress.Insertion.Radial.flow (magneticExtension (normalizedKernel Q)) Δ t
    (Magnet.base (normalizedKernel Q) Δ i)) =
    Stress.Insertion.Radial.flow (magneticExtension (normalizedKernel Q)) Δ t
      (T (Magnet.base (normalizedKernel Q) Δ i)) from action_flow v.system v.orthogonal ht _ _,
    hbase,map_smul,smul_comm]

private theorem apply_mul (v : Source Q Δ m A) (g h : Group3) (x : space Q Δ) :
    action v.system v.orthogonal (g*h) x =
      action v.system v.orthogonal g (action v.system v.orthogonal h x) :=
  DFunLike.congr_fun (map_mul (action v.system v.orthogonal) g h) x

/-- A finite box carries two half-turn odd tables with a common magnetic
coefficient in each model sharing the alphabet action. The initial model
has magnetic coefficient one. -/
theorem Source.frame_of_nonzero (v : Source Q Δ m A)
    (h : ∃ (n : ℕ) (g : (↥(box n) → A) → ℝ),
      ⟪(v.cylinder g).read v.system,Magnet.state (normalizedKernel Q) Δ 0⟫ ≠ 0) :
    ∃ (n : ℕ) (f : Fin 2 → ((↥(box n) → A) → ℝ)),
      (∀ {Q' : FieldLaw 2} {Δ' : ℝ} (v' : Source Q' Δ' m A),
        v'.U.letter = v.U.letter →
        let x := fun i => (v'.cylinder (f i)).read v'.system
        (∀ i, action v'.system v'.orthogonal halfTurn (x i) = -x i) ∧
          ∃ c : ℝ, ∀ i j, ⟪x i,Magnet.state (normalizedKernel Q') Δ' j⟫ =
            if j = i then c else 0) ∧
      ∀ i j, ⟪(v.cylinder (f i)).read v.system,Magnet.state (normalizedKernel Q) Δ j⟫ =
        if j = i then 1 else 0 := by
  obtain ⟨n,g₀,hg⟩ := h
  let c := ⟪(v.cylinder g₀).read v.system,Magnet.state (normalizedKernel Q) Δ 0⟫
  let g := c⁻¹ • g₀
  have hone : ⟪(v.cylinder g).read v.system,Magnet.state (normalizedKernel Q) Δ 0⟫ = 1 := by
    rw [← Source.readLinear_apply]
    change ⟪v.readLinear n (c⁻¹ • g₀),Magnet.state (normalizedKernel Q) Δ 0⟫ = 1
    rw [map_smul,real_inner_smul_left,Source.readLinear_apply]
    exact inv_mul_cancel₀ hg
  let F := (1/2 : ℝ) • (g - g ∘ v.U.pattern firstFlip n)
  let H := (1/2 : ℝ) • (F - F ∘ v.U.pattern halfTurn n)
  let f (i : Fin 2) := if i = 0 then H else H ∘ v.U.pattern swap n
  refine ⟨n,f,?_⟩
  have claim {Q' : FieldLaw 2} {Δ' : ℝ} (v' : Source Q' Δ' m A)
      (hv : v'.U.letter = v.U.letter) :
      let x := fun i => (v'.cylinder (f i)).read v'.system
      let M' := Magnet.state (normalizedKernel Q') Δ'
      (∀ i, action v'.system v'.orthogonal halfTurn (x i) = -x i) ∧
        ∀ i j, ⟪x i,M' j⟫ = if j = i then ⟪(v'.cylinder g).read v'.system,M' 0⟫ else 0 := by
    let T := action v'.system v'.orthogonal
    let L := v'.readLinear n
    let M' := Magnet.state (normalizedKernel Q') Δ'
    have hread (r : (↥(box n) → A) → ℝ) (a : Group3) :
        L (r ∘ v.U.pattern a n) = T a (L r) := by
      dsimp only [L,T]
      rw [← v.pattern_eq v' hv a,Source.readLinear_apply,Source.readLinear_apply,Source.rotated]
    have hF : L F = (1/2 : ℝ) • (L g - T firstFlip (L g)) := by
      change L ((1/2 : ℝ) • (g - g ∘ v.U.pattern firstFlip n)) = _
      rw [map_smul,map_sub,hread]
    have hH : L H = (1/2 : ℝ) • (L F - T halfTurn (L F)) := by
      change L ((1/2 : ℝ) • (F - F ∘ v.U.pattern halfTurn n)) = _
      rw [map_smul,map_sub,hread]
    have hF0 : T firstFlip (M' 0) = -M' 0 := by
      simpa [T,M',firstFlip,Signed.sign] using action_magnet v' firstFlip.2 0
    have hF1 : T firstFlip (M' 1) = M' 1 := by
      simpa [T,M',firstFlip,Signed.sign] using action_magnet v' firstFlip.2 1
    have hHmag (i : Fin 2) : T halfTurn (M' i) = -M' i := by
      simpa [T,M',halfTurn,Signed.sign] using action_magnet v' halfTurn.2 i
    have hS0 : T swap (M' 0) = M' 1 := by
      simpa [T,M',swap,Signed.sign] using action_magnet v' swap.2 0
    have hS1 : T swap (M' 1) = M' 0 := by
      simpa [T,M',swap,Signed.sign] using action_magnet v' swap.2 1
    have hF_pair0 : ⟪L F,M' 0⟫ = ⟪L g,M' 0⟫ := by
      have hi := (T firstFlip).inner_map_map (L g) (M' 0)
      rw [hF0,inner_neg_right] at hi
      rw [hF,real_inner_smul_left,inner_sub_left]
      linarith only [hi]
    have hF_pair1 : ⟪L F,M' 1⟫ = 0 := by
      have hi := (T firstFlip).inner_map_map (L g) (M' 1)
      rw [hF1] at hi
      rw [hF,real_inner_smul_left,inner_sub_left,hi,sub_self,mul_zero]
    have hH_pair (i : Fin 2) : ⟪L H,M' i⟫ = ⟪L F,M' i⟫ := by
      have hi := (T halfTurn).inner_map_map (L F) (M' i)
      rw [hHmag,inner_neg_right] at hi
      rw [hH,real_inner_smul_left,inner_sub_left]
      linarith only [hi]
    have hH_odd : T halfTurn (L H) = -L H := by
      rw [hH,map_smul,map_sub,← apply_mul v',show halfTurn * halfTurn = 1 from rfl,
        show T 1 (L F) = L F from DFunLike.congr_fun (map_one T) _,← neg_sub,smul_neg]
    have hS_odd : T halfTurn (T swap (L H)) = -(T swap (L H)) := by
      rw [← apply_mul v',half_commutes,apply_mul v',hH_odd,map_neg]
    have hS_pair0 : ⟪T swap (L H),M' 0⟫ = 0 := by
      have hi := (T swap).inner_map_map (L H) (M' 1)
      rwa [hS1,hH_pair,hF_pair1] at hi
    have hS_pair1 : ⟪T swap (L H),M' 1⟫ = ⟪L g,M' 0⟫ := by
      have hi := (T swap).inner_map_map (L H) (M' 0)
      rwa [hS0,hH_pair,hF_pair0] at hi
    change (∀ i, T halfTurn (L (f i)) = -L (f i)) ∧
      ∀ i j, ⟪L (f i),M' j⟫ = if j = i then ⟪L g,M' 0⟫ else 0
    constructor
    · intro i
      fin_cases i
      · simpa [f] using hH_odd
      · simpa [f,hread] using hS_odd
    · intro i j
      fin_cases i <;> fin_cases j
      · simpa [f] using (hH_pair 0).trans hF_pair0
      · simpa [f] using (hH_pair 1).trans hF_pair1
      · simpa [f,hread] using hS_pair0
      · simpa [f,hread] using hS_pair1
  refine ⟨fun v' hv => ⟨(claim v' hv).1,_,(claim v' hv).2⟩,?_⟩
  intro i j
  simpa only [hone] using (claim v rfl).2 i j


/-- The finite magnetic frame for a full packet model depends only on its
realized table and its symmetry action. -/
theorem frame_of_nonzero (v : Model Q Δ m A)
    (h : ∃ (n : ℕ) (g : (↥(box n) → A) → ℝ),
      ⟪(v.cylinder g).read v.system,Magnet.state (normalizedKernel Q) Δ 0⟫ ≠ 0) :
    ∃ (n : ℕ) (f : Fin 2 → ((↥(box n) → A) → ℝ)),
      (∀ {Q' : FieldLaw 2} {Δ' : ℝ} (v' : Model Q' Δ' m A),
        v'.U.letter = v.U.letter →
        let x := fun i => (v'.cylinder (f i)).read v'.system
        (∀ i, action v'.system v'.orthogonal halfTurn (x i) = -x i) ∧
          ∃ c : ℝ, ∀ i j, ⟪x i,Magnet.state (normalizedKernel Q') Δ' j⟫ =
            if j = i then c else 0) ∧
      ∀ i j, ⟪(v.cylinder (f i)).read v.system,Magnet.state (normalizedKernel Q) Δ j⟫ =
        if j = i then 1 else 0 := by
  obtain ⟨n,f,hf,hv⟩ := (Source.ofModel v).frame_of_nonzero h
  refine ⟨n,f,?_,hv⟩
  intro Q' Δ' v' h'
  exact hf (Source.ofModel v') h'

/-- A full inner realization supplies a finite table with a nonzero magnetic
pairing whenever the magnetic energy belongs to its band. -/
theorem frame (v : Model Q Δ m A) (h : Low.Inner v) (hΔ : Δ ≤ 3) :
    ∃ (n : ℕ) (f : Fin 2 → ((↥(box n) → A) → ℝ)),
      (∀ {Q' : FieldLaw 2} {Δ' : ℝ} (v' : Model Q' Δ' m A),
        v'.U.letter = v.U.letter →
        let x := fun i => (v'.cylinder (f i)).read v'.system
        (∀ i, action v'.system v'.orthogonal halfTurn (x i) = -x i) ∧
          ∃ c : ℝ, ∀ i j, ⟪x i,Magnet.state (normalizedKernel Q') Δ' j⟫ =
            if j = i then c else 0) ∧
      ∀ i j, ⟪(v.cylinder (f i)).read v.system,Magnet.state (normalizedKernel Q) Δ j⟫ =
        if j = i then 1 else 0 := by
  apply frame_of_nonzero v
  let M := Magnet.state (normalizedKernel Q) Δ
  have hM : M 0 ∈ Low.band Q Δ :=
    Stress.Insertion.Radial.band_mono hΔ ((v.system.geometry.eigen 0).band)
  obtain ⟨n,g,hg⟩ := h (M 0) hM
  have he := (Submodule.mem_orthogonal' _ _).mp hg (M 0) hM
  have hm : ⟪M 0,M 0⟫ = 1 := by
    simpa using orthonormal_iff_ite.mp v.system.geometry.orthonormal 0 0
  rw [inner_sub_left,hm,sub_eq_zero] at he
  exact ⟨n,g,he.trans_ne one_ne_zero⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
