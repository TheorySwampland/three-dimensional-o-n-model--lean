module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Series

/-! Separate the two parts of a full word under a product
reader. A comparison with this reader pays twice for one small
cube and does not accumulate over larger cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (combine grouped)
open UniqueCFT.Report (Law)
open Lookup.Single (Near)
open scoped Classical

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {n l N : ℕ} {δ ε : ℝ}

def Series.projected (V : Series A C n) (u : B → A) : Series B C n where
  read i := project (V.read i) u
  step i := by
    obtain ⟨J,hJ⟩ := V.step i
    exact ⟨J,by rw [hJ]; rfl⟩

omit [Fintype A] [Fintype B] in
theorem Series.tier_project (V : Series A C n) (u : B → A) (i : ℕ) (hi : i ≤ N) :
    (V.projected u).tier N i hi = project (V.tier N i hi) u := rfl

variable (P : Sensor A 0 l) (Q : Sensor B 0 l)
    (J : Word B n → Law C) (W : Word A n → Law D)

theorem row_split :
    row (P.pair Q) (pair (project J Prod.snd) (project W Prod.fst)) =
      (row (P.pair Q) (project J Prod.snd)).pair (row P W) := by
  refine sensor_eq fun σ i => ?_
  let p := (grouped P n).read σ i
  let q := (grouped Q n).read σ i
  let v := (grouped (P.pair Q) n).read σ i
  have factor (f : Word B n → ℝ) (g : Word A n → ℝ) :
      v.mean (fun w => f (fun d => (w d).2) * g (fun d => (w d).1)) = q.mean f * p.mean g := by
    let e : Word (A × B) n ≃ Word B n × Word A n :=
      (Equiv.arrowProdEquivProdArrow _ (fun _ => A) (fun _ => B)).trans (Equiv.prodComm _ _)
    rw [← Law.pair_factor,Law.mean,← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hm : v.mass (e.symm z) = q.mass z.1 * p.mass z.2 :=
      Finset.prod_mul_distrib.trans (mul_comm _ _)
    rw [hm]
    rfl
  ext z
  let f (w : Word B n) := (J w).mass z.1
  let g (w : Word A n) := (W w).mass z.2
  have hu : v.mean (fun w => f (fun d => (w d).2)) = q.mean f := by
    simpa only [mul_one,Law.mean_const] using factor f (fun _ => 1)
  change v.mean (fun w => f (fun d => (w d).2) * g (fun d => (w d).1)) =
    v.mean (fun w => f (fun d => (w d).2)) * p.mean g
  rw [hu,factor]

variable {P Q} {X : Sensor (A × B) 0 l} {Y : Sensor C 0 (combine n l)}

theorem local_pair (h : Near δ X (P.pair Q)) (hJ : Near ε (row X (project J Prod.snd)) Y) :
    let a := (box n).card * δ
    Near (a + ((a+ε)+0)) (row X (pair (project J Prod.snd) (project W Prod.fst)))
      (Y.pair (row P W)) := by
  intro a
  have hd : Near a (grouped X n) (grouped (P.pair Q) n) := Survey.group h n
  have hxy : Near ((a+ε)+0) (row (P.pair Q) (pair (project J Prod.snd) (project W Prod.fst)))
      (Y.pair (row P W)) := by
    rw [row_split]
    exact Survey.pair (Survey.triangle (Survey.collapse (Survey.reverse hd) (project J Prod.snd)) hJ)
      (Near.refl _ le_rfl)
  intro π i hi
  exact Survey.triangle (Survey.collapse hd (pair (project J Prod.snd) (project W Prod.fst))) hxy hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
