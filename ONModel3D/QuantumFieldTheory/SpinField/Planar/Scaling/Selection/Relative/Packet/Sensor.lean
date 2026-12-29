module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! Distinct output cells use disjoint sets of fine letters. The
normalized dilation restores the original hidden law after regrouping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor

open Critical Reference Meet MeasureTheory UniqueCFT.Report QFTInfra.Foundation Stress
open Recovery.Letter.Restart (wide)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ}

theorem preserving {μ : FieldLaw 2} {Δ : ℝ} (hμ : ConformalLaw μ Δ) (m : ℕ) :
    MeasurePreserving (D Δ m) μ.toMeasure μ.toMeasure := by
  refine ⟨measurable Δ m,?_⟩
  let w := (width m:ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (width_pos _)
  let R := fun ω : Field 2 => ω.comp (Dilation.pull (wide m))
  let T := fun ω : Field 2 => (w^3 / w^Δ) • ω
  let S := fun ω : Field 2 => w^(Δ-3) • ω
  have ht : Measurable T := (continuous_const_smul _).measurable
  have hs : Measurable S := (continuous_const_smul _).measurable
  have hr : Measurable R := ((Dilation.pull (wide m)).precomp ℝ).continuous.measurable
  have he : μ.toMeasure.map R = μ.toMeasure.map S :=
    congrArg ProbabilityMeasure.toMeasure (Meet.Restart.scales hμ (wide m))
  have hi : T ∘ S = id := by
    funext ω
    unfold T S
    simp only [Function.comp_apply,smul_smul,Real.rpow_sub hw,
      show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    rw [div_mul_div_cancel₀ (Real.rpow_pos_of_pos hw Δ).ne',div_self (pow_ne_zero _ hw.ne'),
      one_smul]
    rfl
  change μ.toMeasure.map (T ∘ R) = _
  rw [← Measure.map_map ht hr,he,Measure.map_map ht hs,hi,Measure.map_id]

open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)

variable {K : Channel (width m) A}

private def address (hc : Mixing.Interior K) (s : Finset Site) :
    ↥s × ↥K.cell ≃ ↥(K.support s) := by
  refine Equiv.ofBijective (fun p => K.address p.1 p.2) ⟨?_,?_⟩
  · rintro ⟨i,j⟩ ⟨u,v⟩ h
    have he : child m i.val (Terminal.cell hc j) = child m u.val (Terminal.cell hc v) :=
      congrArg Subtype.val h
    have hi := mem_tile.mp (child_mem m i.val (Terminal.cell hc j))
    rw [he,mem_tile.mp (child_mem m u.val (Terminal.cell hc v))] at hi
    obtain rfl : i = u := Subtype.ext hi.symm
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  · rintro ⟨x,hx⟩
    obtain ⟨i,hi,hw⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(⟨i,hi⟩,⟨d,hd⟩),rfl⟩

private def group (hc : Mixing.Interior K) (s : Finset Site) :
    (↥(K.support s) → A) ≃ (↥s → ↥K.cell → A) where
  toFun w i j := w (address hc s (i,j))
  invFun h j := h ((address hc s).symm j).1 ((address hc s).symm j).2
  left_inv := by intro w; funext j; simp
  right_inv := by intro h; funext i d; simp

private theorem grouped (hc : Mixing.Interior K) (s : Finset Site) (p : Site → Law A)
    (w : ↥(K.support s) → A) :
    (Law.array (fun i : ↥s => Law.array fun j : ↥K.cell => p (width m • i.val + j.val))).mass
      (group hc s w) = (Law.array fun j : ↥(K.support s) => p j.val).mass w := by
  have he := Fintype.prod_equiv (address hc s)
    (fun z => (p (width m • z.1.val + z.2.val)).mass (w (address hc s z)))
    (fun j => (p j.val).mass (w j)) (fun _ => rfl)
  rw [Fintype.prod_prod_type] at he
  exact he

private theorem private_law (hc : Mixing.Interior K) (s : Finset Site) (Δ : ℝ)
    (U : Reader A) (ω : Field 2) (a : ↥s → A) :
    ∏ i : ↥s, ((step Δ K U).sensor.read ω i.val).mass (a i) =
      ∑ w : ↥(K.support s) → A,
        (Law.array fun j : ↥(K.support s) => U.sensor.read (D Δ m ω) j.val).mass w *
          (K.block s w).mass a := by
  simp only [step_read]
  change (Law.array (fun i : ↥s => (Law.array (fun j : ↥K.cell =>
    U.sensor.read (D Δ m ω) (width m • i.val + j.val))).bind K.rule)).mass a = _
  rw [← Law.array_bind _ (fun _ => K.rule),Law.bind_mass,Law.mean]
  symm
  refine Fintype.sum_equiv (group hc s) _ _ fun w => ?_
  rw [grouped hc s (U.sensor.read (D Δ m ω)) w]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] {μ : FieldLaw 2} {Δ : ℝ}

theorem push (hc : Mixing.Interior K) (hμ : ConformalLaw μ Δ) (U : Reader A) :
    (step Δ K U).sensor.draw μ = K.push (U.sensor.draw μ) := by
  apply entries_injective
  funext s a
  let V := K.support s
  let P := fun ω => Law.array fun j : ↥V => U.sensor.read ω j.val
  have hm (w : ↥V → A) : Measurable fun ω => (P ω).mass w :=
    Finset.measurable_prod _ fun i _ => U.sensor.measurable i.val (w i)
  have hi (w : ↥V → A) : Integrable (fun ω => (P (D Δ m ω)).mass w) μ.toMeasure := by
    refine (integrable_const (μ := μ.toMeasure) (1:ℝ)).mono'
      ((hm w).comp (measurable Δ m)).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg ((P _).positive w).le]
    exact (P _).le_one w
  rw [Reference.Sensor.draw_entries,K.update]
  simp_rw [private_law hc]
  rw [integral_finsetSum _ fun w _ => (hi w).mul_const ((K.block s w).mass a)]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_mul_const,Reference.Sensor.draw_entries]
  refine congrArg (fun t => t * (K.block s w).mass a) ?_
  exact (integral_map (measurable Δ m).aemeasurable (hm w).aestronglyMeasurable).symm.trans
    (congrArg (fun ρ => ∫ ω, (P ω).mass w ∂ρ) (preserving hμ m).map_eq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor
end
